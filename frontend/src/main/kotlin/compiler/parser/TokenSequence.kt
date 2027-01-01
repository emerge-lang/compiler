package compiler.parser

import compiler.lexer.Span
import compiler.lexer.Token
import compiler.transact.Position
import compiler.transact.TransactionalSequence

class TokenSequence(val tokens: List<Token>, val initialSpan: Span) : TransactionalSequence<Token, Position>(tokens)
{
    override var currentPosition: Position = Position(0)

    val currentSpan: Span
        get() {
            var index = currentPosition.sourceIndex
            if (index > tokens.lastIndex) {
                index = tokens.lastIndex
            }

            return tokens.getOrNull(index)?.span ?: initialSpan
        }

    override fun copyOfPosition(position: Position): Position = Position(position.sourceIndex)
}