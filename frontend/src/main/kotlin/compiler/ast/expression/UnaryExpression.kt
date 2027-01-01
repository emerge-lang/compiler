package compiler.ast.expression

import compiler.InternalCompilerError
import compiler.ast.AstSemanticOperator
import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundUnaryExpression
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.Operator
import compiler.lexer.OperatorToken

private val OPERATOR_FUNCTION_NAME_MAPPING: Map<Any, String> = mapOf(
    Operator.MINUS to "unaryMinus",
    Keyword.NOT to "bitwiseNot",
)

class UnaryExpression(
    val operator: AstSemanticOperator,
    val valueExpression: Expression,
    /** set if [operator] binds weaker than this operator directly enclosing it, see [compiler.diagnostic.PrefixOperatorNeedsParenthesesDiagnostic] */
    val weakerThanEnclosingOperator: AstSemanticOperator? = null,
):Expression {
    override val span = operator.token.span .. valueExpression.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundUnaryExpression {
        val functionName = OPERATOR_FUNCTION_NAME_MAPPING[operator.operatorElement]
            ?: throw InternalCompilerError("Unsupported unary operator ${operator.token}")

        val hiddenInvocation = InvocationExpression(
            MemberAccessExpression(
                valueExpression,
                OperatorToken(Operator.DOT, operator.token.span),
                IdentifierToken(functionName, operator.token.span),
            ),
            null,
            emptyList(),
            operator.token.span .. valueExpression.span,
        )

        return BoundUnaryExpression(
            context,
            this,
            hiddenInvocation.bindTo(context),
        )
    }
}