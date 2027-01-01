package compiler.ast

import compiler.ast.Statement.Companion.chain
import compiler.binding.BoundCodeChunk
import compiler.binding.context.ExecutionScopedCTContext
import compiler.lexer.Span

/**
 * A piece of executable code
 */
class AstCodeChunk(
    val statements: List<Statement>,
    override val span: Span,
) : Expression {
    constructor(statements: List<Statement>) : this(
        statements,
        if (statements.isEmpty()) Span.UNKNOWN else statements.first().span .. statements.last().span,
    )
    override fun bindTo(context: ExecutionScopedCTContext): BoundCodeChunk {
        val boundStatements = statements.chain(context).toList()
        return BoundCodeChunk(context, this, boundStatements)
    }
}