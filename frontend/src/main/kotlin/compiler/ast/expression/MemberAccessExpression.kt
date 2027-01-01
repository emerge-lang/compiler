package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundMemberVariableReadExpression
import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken

/**
 * Models member access (`obj.member`). When evaluated like usual, attempts to access defined properties and extension
 * properties only.
 *
 * Member method invocation is handled by [InvocationExpression]. When its receiver expression is a [MemberAccessExpression],
 * it leftHandSide tries to resolve a member function with the [memberName] before evaluating this expression.
 *
 * @param accessOperatorToken must be either [Operator.DOT] or [Operator.SAFEDOT]
 */
class MemberAccessExpression(
    val valueExpression:Expression,
    val accessOperatorToken: OperatorToken,
    val memberName: IdentifierToken
) :Expression {
    override val span = memberName.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundMemberVariableReadExpression {
        return BoundMemberVariableReadExpression(
            context,
            this,
            valueExpression.bindTo(context),
            accessOperatorToken.operator == Operator.SAFEDOT,
            memberName.value
        )
    }
}