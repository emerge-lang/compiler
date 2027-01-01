package compiler.diagnostic

import compiler.ast.Expression

class OperatorNotDeclaredDiagnostic(message: String, val expression: Expression) : Diagnostic(
    Severity.ERROR,
    message,
    expression.span
) {
    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is OperatorNotDeclaredDiagnostic) return false

        if (expression != other.expression) return false

        return true
    }

    override fun hashCode(): Int {
        return expression.hashCode()
    }
}