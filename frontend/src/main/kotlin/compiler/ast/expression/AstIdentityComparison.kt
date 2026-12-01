package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundIdentityComparisonExpression
import compiler.lexer.Span

/**
 * Whether [lhs] and [rhs] evaluate to the same object. There is no syntax for this: only the compiler generates it,
 * e.g. for the `equals` of atoms ([compiler.ast.AtomCode]). Identity is not observable in emerge code in general,
 * because for const objects and values it would depend on choices the compiler is free to make: whether two equal
 * string literals are one object, whether a value is boxed, and so on.
 *
 * Both operands must evaluate to references, never to values of a value type (see `IrIdentityComparisonExpression`).
 */
class AstIdentityComparison(
    override val span: Span,
    val lhs: Expression,
    val rhs: Expression,
) : Expression {
    override fun bindTo(context: ExecutionScopedCTContext): BoundIdentityComparisonExpression {
        val boundLhs = lhs.bindTo(context)
        val boundRhs = rhs.bindTo(boundLhs.modifiedContext)
        return BoundIdentityComparisonExpression(context, this, boundLhs, boundRhs)
    }
}
