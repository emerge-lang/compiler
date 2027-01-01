package compiler.ast.expression;

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.lexer.Span

/**
 * Wraps another [Expression] in order to influence evaluation order and operator precedence. The evidence of the
 * parenthesis is lost when binding this to a context: [.bindTo(CTContext)] delegates to [Expression.bindTo] of [nested].
 */
class ParenthesisedExpression(
    val nested: Expression,
    override val span: Span,
) : Expression {
    override fun bindTo(context: ExecutionScopedCTContext): BoundExpression<*> {
        return nested.bindTo(context)
    }
}
