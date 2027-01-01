package compiler.parser

import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Token

fun isNewline(token: Token): Boolean = token == OperatorToken(Operator.NEWLINE)
fun isNewline(thing: Any): Boolean = thing is Token && isNewline(thing)

/**
 * Whether this token terminates a statement or declaration the way a semantic newline does; see
 * [compiler.parser.grammar.SemanticNewline].
 */
fun isSemanticNewline(token: Token): Boolean = isNewline(token) || token == OperatorToken(Operator.SEMICOLON)
