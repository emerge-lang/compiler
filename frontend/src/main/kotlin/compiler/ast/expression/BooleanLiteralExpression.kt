package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundBooleanLiteralExpression
import compiler.lexer.Span

class BooleanLiteralExpression(
    override val span: Span,
    val value: Boolean
) : Expression {
    override fun bindTo(context: ExecutionScopedCTContext) = BoundBooleanLiteralExpression(context, this, value)
}