package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.AfterIndexExecutionScopedCTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundIndexAccessExpression
import compiler.binding.expression.BoundIntegerLiteral
import compiler.binding.expression.BoundStringLiteralCodepointExpression
import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.GET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.SLICE_FN_NAME

class AstIndexAccessExpression(
    val valueExpression: Expression,
    sBraceOpen: OperatorToken,
    val indexExpression: Expression,
    sBraceClose: OperatorToken,
) : Expression {
    override val span: Span = (sBraceOpen.span .. indexExpression.span) .. sBraceClose.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundExpression<*> {
        tryBindAsCodepointOfLiteral(context)?.let { return it }

        val indexedValue = AstSharedValueExpression(valueExpression)
        val (functionName, arguments) = if (indexExpression is AstRangeExpression && !indexExpression.endInclusive) {
            Pair(SLICE_FN_NAME, listOf(indexExpression.start, indexExpression.end))
        } else {
            Pair(GET_AT_INDEX_FN_NAME, listOf(indexExpression))
        }

        val boundInvocation = InvocationExpression(
            MemberAccessExpression(
                indexedValue,
                OperatorToken(Operator.DOT, span),
                IdentifierToken(functionName, span),
            ),
            null,
            arguments.map { AstIndexExpressionScope(it, indexedValue) },
            span,
        ).bindTo(context)

        return BoundIndexAccessExpression(
            boundInvocation.context,
            this,
            boundInvocation,
            AfterIndexExecutionScopedCTContext(boundInvocation.modifiedContext, indexedValue),
        )
    }

    /**
     * @return `"#"[0]` as a constant; null if this is anything else. Indices that aren't valid for any string are left
     * to the regular invocation of `getAtIndex`, which reports them.
     */
    private fun tryBindAsCodepointOfLiteral(context: ExecutionScopedCTContext): BoundStringLiteralCodepointExpression? {
        if (valueExpression !is StringLiteralExpression || indexExpression !is NumericLiteralExpression) {
            return null
        }

        val index = (indexExpression.bindTo(context) as? BoundIntegerLiteral)?.integer ?: return null
        if (index.signum() < 0) {
            return null
        }

        return BoundStringLiteralCodepointExpression(context, this, valueExpression, index)
    }
}