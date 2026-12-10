/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.lexer

import compiler.diagnostic.Diagnosis
import compiler.diagnostic.IllegalEscapeSequenceDiagnostic

/**
 * @param diagnosis receives errors in the source code, e.g. an [IllegalEscapeSequenceDiagnostic]. Lexing continues
 * after such an error, so that further errors can be found.
 * @param addTrailingNewline if true, this function will make sure there is a trailing newline token in
 * the result and that the very last token is an [EndOfInputToken].
 */
fun lex(sourceFile: LexerSourceFile, diagnosis: Diagnosis, addTrailingNewline: Boolean = true): Array<Token> {
    val iterator = PositionTrackingCodePointTransactionalSequence(sourceFile.content.codePoints().toArray())
    val tokens = ArrayList<Token>()

    tokenLoop@ while (iterator.hasNext) {
        iterator.skipWhitespace()
        if (!iterator.hasNext) {
            break@tokenLoop
        }

        val numericLiteralToken = iterator.tryMatchNumericLiteral(sourceFile)
        if (numericLiteralToken != null) {
            tokens.add(numericLiteralToken)
            continue@tokenLoop
        }

        val operatorToken = iterator.tryMatchOperator(sourceFile)
        if (operatorToken != null) {
            if (operatorToken.operator == Operator.COMMENT) {
                iterator.skipRestOfLine()
                continue@tokenLoop
            }

            tokens.add(operatorToken)

            when (operatorToken.operator) {
                Operator.STRING_DELIMITER -> {
                    val (content, contentLocation) = iterator.collectStringContent(sourceFile, diagnosis)
                    tokens.add(StringLiteralContentToken(contentLocation, content))
                    if (!iterator.hasNext) {
                        break@tokenLoop
                    }
                    val endDelimiter = iterator.tryMatchOperator(sourceFile)
                    check(endDelimiter != null && endDelimiter.operator == Operator.STRING_DELIMITER)
                    tokens.add(endDelimiter)
                }
                Operator.IDENTIFIER_DELIMITER -> {
                    val (content, contentLocation) = iterator.collectDelimitedIdentifierContent(sourceFile)
                    tokens.add(DelimitedIdentifierContentToken(contentLocation, content))
                    if (!iterator.hasNext) {
                        break@tokenLoop
                    }
                    val endDelimiter = iterator.tryMatchOperator(sourceFile)
                    check(endDelimiter != null && endDelimiter.operator == Operator.IDENTIFIER_DELIMITER)
                    tokens.add(endDelimiter)
                }
                else -> {}
            }

            continue@tokenLoop
        }

        // IDENTIFIER or KEYWORD
        val text = iterator.collectUntilOperatorOrWhitespace(sourceFile)

        // check against keywords
        val keyword = Keyword.entries.firstOrNull { it.text == text.first }

        if (keyword != null) {
            tokens.add(KeywordToken(keyword, text.first, text.second))
            continue@tokenLoop
        }

        tokens.add(IdentifierToken(text.first, text.second))
    }

    if (addTrailingNewline) {
        // this is not needed for lexing or parsing in general; but the grammar for the emerge language wants
        // a newline at the end of the file, always
        var lastToken = tokens.lastOrNull()
        if (lastToken !is OperatorToken || lastToken.operator != Operator.NEWLINE) {
            tokens.add(
                OperatorToken(
                    Operator.NEWLINE,
                    lastToken?.span?.copy(
                        fromLineNumber = lastToken.span.toLineNumber,
                        fromColumnNumber = lastToken.span.toColumnNumber + 1u,
                        toColumnNumber = lastToken.span.toColumnNumber + 1u,
                    ) ?: Span(sourceFile, 1u, 1u, 1u, 1u)
                )
            )
        }

        lastToken = tokens.last()
    }

    // this is also not strictly needed for lexing, but enables parsing
    tokens.add(EndOfInputToken(tokens.last().span))

    return tokens.toTypedArray()
}

private fun PositionTrackingCodePointTransactionalSequence.skipWhitespace() {
    while (peek()?.isWhitespace == true)
    {
        nextOrThrow()
    }
}

private fun PositionTrackingCodePointTransactionalSequence.skipRestOfLine() {
    while (hasNext) {
        val next = peek()!!
        if (next.isLinefeed) {
            break
        }
        nextOrThrow()
    }
}

private fun PositionTrackingCodePointTransactionalSequence.nextCodePointsAsString(sourceFile: LexerSourceFile, n: Int): Pair<String, Span>? {
    check(n > 0)
    if (nCodePointsRemaining < n) {
        return null
    }

    val buf = StringBuffer(n)
    buf.appendCodePoint(nextOrThrow().value)
    val start = currentPosition
    repeat(n - 1) {
        buf.appendCodePoint(nextOrThrow().value)
    }

    return Pair(buf.toString(), Span(sourceFile, start, currentPosition))
}

private fun PositionTrackingCodePointTransactionalSequence.tryMatchOperator(sourceFile: LexerSourceFile, doCommit: Boolean = true): OperatorToken? {
    for (operator in Operator.valuesSortedForLexing) {
        mark()

        val nextText = nextCodePointsAsString(sourceFile, operator.text.length)
        if (nextText != null && nextText.first == operator.text) {
            if (doCommit) commit() else rollback()
            return OperatorToken(operator, nextText.second)
        }

        rollback()
    }

    return null
}

private fun PositionTrackingCodePointTransactionalSequence.collectUntilOperatorOrWhitespace(sourceFile: LexerSourceFile): Pair<String, Span> {
    val buf = StringBuilder()
    var start: SourceSpot? = null

    while (hasNext) {
        val operator = tryMatchOperator(sourceFile, false)
        if (operator != null) break

        if (peek()!!.isWhitespace) {
            break
        }

        buf.appendCodePoint(nextOrThrow().value)
        start = start ?: currentPosition
    }

    return Pair(buf.toString(), Span(sourceFile, start ?: currentPosition, currentPosition))
}

private fun PositionTrackingCodePointTransactionalSequence.tryMatchNumericLiteral(sourceFile: LexerSourceFile): NumericLiteralToken? {
    val startLocation = currentPosition
    val firstCodePoint = peek() ?: return null
    if (!firstCodePoint.isDigit) {
        return null
    }

    // NUMERIC_LITERAL
    val (firstIntegerString, firstIntegerStringLocation) = collectUntilOperatorOrWhitespace(sourceFile)
    if (peek() == DECIMAL_SEPARATOR) {
        mark()

        // skip the dot
        nextOrThrow()

        if (peek()?.isDigit != false) {
            // <DIGIT, ...> <DOT> <DIGIT, ...> => Floating point literal

            // floating point literal
            val floatBuilder = StringBuilder()
            floatBuilder.append(firstIntegerString)
            floatBuilder.appendCodePoint(DECIMAL_SEPARATOR.value)
            val (fractionalString, fractionalStringLocation) = collectUntilOperatorOrWhitespace(sourceFile)
            floatBuilder.append(fractionalString)

            // return numericStr later
            return NumericLiteralToken(
                Span(sourceFile, startLocation.lineNumber, startLocation.columnNumber, fractionalStringLocation.toLineNumber, fractionalStringLocation.toColumnNumber),
                floatBuilder.toString(),
            )
        }
        else {
            // <DIGIT, ...> <DOT> <!DIGIT, ...> => member access on numeric literal
            // rollback before the ., so that the next invocation yields an OperatorToken
            rollback()

            // return numericStr later
        }
    }

    return NumericLiteralToken(
        Span(sourceFile, startLocation.lineNumber, startLocation.columnNumber, firstIntegerStringLocation.toLineNumber, firstIntegerStringLocation.toColumnNumber),
        firstIntegerString,
    )
}

private fun PositionTrackingCodePointTransactionalSequence.collectStringContent(sourceFile: LexerSourceFile, diagnosis: Diagnosis): Pair<String, Span> {
    val data = StringBuilder()
    var start: SourceSpot? = null
    while (true) {
        val peeked = peek() ?: break

        if (peeked == STRING_DELIMITER) {
            // ending delimiter will be processed by the caller
            break
        }

        nextOrThrow() // consume
        start = start ?: currentPosition
        if (peeked == STRING_ESCAPE_CHAR) {
            collectEscapeSequence(sourceFile, diagnosis)?.let { data.appendCodePoint(it.value) }
        } else {
            data.appendCodePoint(peeked.value)
        }
    }

    return Pair(data.toString(), Span(sourceFile, start ?: currentPosition, currentPosition))
}

/**
 * To be called right after consuming the [STRING_ESCAPE_CHAR]; consumes the rest of the escape sequence.
 * @return the code point the escape sequence stands for, or `null` if it is illegal. In that case, an
 * [IllegalEscapeSequenceDiagnostic] has been added to [diagnosis].
 */
private fun PositionTrackingCodePointTransactionalSequence.collectEscapeSequence(sourceFile: LexerSourceFile, diagnosis: Diagnosis): CodePoint? {
    val escapeStart = currentPosition
    fun illegal(reason: String): CodePoint? {
        diagnosis.add(IllegalEscapeSequenceDiagnostic(reason, Span(sourceFile, escapeStart, currentPosition)))
        return null
    }

    if (!hasNext) {
        return illegal("the source file ends in the middle of the escape sequence")
    }
    val kind = nextOrThrow()
    if (kind == UNICODE_ESCAPE_CHAR) {
        return collectUnicodeEscapeSequence(::illegal)
    }
    if (kind == STRING_INTERPOLATION_OPEN) {
        // reserved, see docs/string-literals.md
        return illegal("string interpolation \\{…} is not supported yet; to write a backslash followed by {, use \\\\{")
    }

    return ESCAPE_SEQUENCES[kind]
        ?: illegal("unknown escape sequence; supported are ${ESCAPE_SEQUENCES.keys.joinToString { "\\" + Character.toString(it.value) }} and \\u{…}")
}

/**
 * Parses the part after `\u` of a unicode escape sequence like `\u{1F600}`. Only allows unicode scalar values,
 * so that every string literal can be encoded as valid UTF-8.
 */
private fun PositionTrackingCodePointTransactionalSequence.collectUnicodeEscapeSequence(illegal: (String) -> CodePoint?): CodePoint? {
    if (peek() != UNICODE_ESCAPE_OPEN) {
        return illegal("expected the code point in braces, e.g. \\u{1F600}")
    }
    nextOrThrow()

    var value = 0
    var nDigits = 0
    while (true) {
        val digitValue = peek()?.hexDigitValue ?: break
        nextOrThrow()
        nDigits++
        if (nDigits <= UNICODE_ESCAPE_MAX_DIGITS) {
            value = value * 16 + digitValue
        }
    }

    // anything else, most importantly the end of the string literal, is left for the caller to process
    if (peek() != UNICODE_ESCAPE_CLOSE) {
        return illegal("expected hexadecimal digits followed by a closing }")
    }
    nextOrThrow()

    return when {
        nDigits == 0 -> illegal("the braces must contain the code point in hexadecimal, e.g. \\u{1F600}")
        nDigits > UNICODE_ESCAPE_MAX_DIGITS -> illegal("the code point must have at most $UNICODE_ESCAPE_MAX_DIGITS hexadecimal digits")
        value > Character.MAX_CODE_POINT -> illegal("U+%X is not a unicode code point, the highest one is U+%X".format(value, Character.MAX_CODE_POINT))
        value in Character.MIN_SURROGATE.code..Character.MAX_SURROGATE.code -> illegal("U+%X is a surrogate; surrogates cannot be encoded in UTF-8".format(value))
        else -> CodePoint(value)
    }
}

/**
 * The value of this code point as an ASCII hexadecimal digit, or `null` if it isn't one. Unlike [Character.digit],
 * doesn't accept non-ASCII digits.
 */
private val CodePoint.hexDigitValue: Int? get() = when (value) {
    in '0'.code..'9'.code -> value - '0'.code
    in 'a'.code..'f'.code -> value - 'a'.code + 10
    in 'A'.code..'F'.code -> value - 'A'.code + 10
    else -> null
}

private fun PositionTrackingCodePointTransactionalSequence.collectDelimitedIdentifierContent(sourceFile: LexerSourceFile): Pair<String, Span> {
    val data = StringBuilder()
    var start: SourceSpot? = null
    while (true) {
        val peeked = peek() ?: break

        if (peeked == IDENTIFIER_DELIMITER) {
            // ending delimiter will be processed by the caller
            break
        }

        nextOrThrow()
        start = start ?: currentPosition
        data.appendCodePoint(peeked.value)
    }

    return Pair(data.toString(), Span(sourceFile, start ?: currentPosition, currentPosition))
}

private val ESCAPE_SEQUENCES: Map<CodePoint, CodePoint> = mapOf<Char, Char>(
    'n' to '\n',
    't' to '\t',
    'r' to '\r',
    '"' to '"',
    '\\' to '\\',
    '0' to '\u0000',
).entries.associate {
    CodePoint(it.key.code) to CodePoint(it.value.code)
}

private val STRING_INTERPOLATION_OPEN = CodePoint('{'.code)
private val UNICODE_ESCAPE_CHAR = CodePoint('u'.code)
private val UNICODE_ESCAPE_OPEN = CodePoint('{'.code)
private val UNICODE_ESCAPE_CLOSE = CodePoint('}'.code)
private const val UNICODE_ESCAPE_MAX_DIGITS = 6
