package compiler.diagnostic

import compiler.binding.expression.BoundExpression
import compiler.lexer.Operator
import compiler.lexer.OperatorToken

/**
 * Reported when an expression is used in a way that requires it to be non-null but the type of the expression is nullable.
 */
data class UnsafeObjectTraversalDiagnostic(
    val nullableExpression: BoundExpression<*>,
    val faultyAccessOperator: OperatorToken
) : Diagnostic(
    Severity.ERROR,
    "Receiver expression could evaluate to null (type is ${nullableExpression.type}). " +
        "Assert non null (operator ${Operator.NOTNULL.text}) or use the safe object traversal operator ${Operator.SAFEDOT.text}",
    faultyAccessOperator.span,
) {
    override fun toString() = super.toString()
}