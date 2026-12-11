package compiler.ast

import compiler.binding.BoundAnnotatedExpression
import compiler.binding.BoundAnnotatedStatement
import compiler.binding.BoundStatement
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundExpression

/**
 * A [Statement] in a code chunk with annotations written in front of it, e.g. `#[Suppress(SideEffectInCondition)]`
 */
class AstAnnotatedStatement(
    val annotations: AstAnnotationSet,
    val statement: Statement,
) : Statement {
    override val span get() = statement.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundStatement<*> {
        val boundStatement = statement.bindTo(context)
        return if (boundStatement is BoundExpression<*>) {
            lateinit var wrapper: BoundAnnotatedExpression
            wrapper = BoundAnnotatedExpression(this, annotations.bindTo(context, { wrapper }), boundStatement)
            wrapper
        } else {
            lateinit var wrapper: BoundAnnotatedStatement
            wrapper = BoundAnnotatedStatement(this, annotations.bindTo(context, { wrapper }), boundStatement)
            wrapper
        }
    }
}
