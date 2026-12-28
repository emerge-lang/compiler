package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundSharedValueExpression
import compiler.binding.expression.BoundSharedValueReference

/**
 * Evaluates [value] once, but can be referred to more than once: the first [bindTo] binds [value], all later ones
 * refer to the result of that one evaluation. The first binding must also be evaluated first at runtime.
 */
class AstSharedValueExpression(
    val value: Expression,
    /** see [BoundSharedValueExpression.isHeldByStatement] */
    private val isHeldByStatement: Boolean = false,
) : Expression {
    override val span get() = value.span

    /** the binding of [value], once there is one */
    var sharedValue: BoundSharedValueExpression? = null
        private set

    override fun bindTo(context: ExecutionScopedCTContext): BoundExpression<*> {
        sharedValue?.let { return BoundSharedValueReference(context, this, it) }
        return BoundSharedValueExpression(value.bindTo(context), isHeldByStatement).also { sharedValue = it }
    }
}

/**
 * Refers to the result of [shared], which must have been bound already, in a place that is only reached if it is not null.
 */
class AstNonNullSharedValueReference(val shared: AstSharedValueExpression) : Expression {
    override val span get() = shared.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundExpression<*> {
        return BoundSharedValueReference(context, this, shared.sharedValue!!, isKnownNotNull = true)
    }
}
