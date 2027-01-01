package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundNotNullExpression
import compiler.lexer.OperatorToken

/** A not-null enforcement expression created by the !! operator */
class NotNullExpression(
    val nullableExpression:Expression,
    val notNullOperator: OperatorToken
) :Expression
{
    override val span = nullableExpression.span

    override fun bindTo(context: ExecutionScopedCTContext) = BoundNotNullExpression(
        context,
        this,
        nullableExpression.bindTo(context)
    )
}