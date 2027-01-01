package compiler.diagnostic

import compiler.lexer.IdentifierToken

/**
 * Reported when the identifier [expr] is used but it is not defined at that point.
 */
class UndefinedIdentifierDiagnostic(val expr: IdentifierToken, messageOverride: String? = null) : Diagnostic(
    Severity.ERROR,
    messageOverride ?: "${expr.value} is not defined",
    expr.span
) {
    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (javaClass != other?.javaClass) return false

        other as UndefinedIdentifierDiagnostic

        if (expr != other.expr) return false

        return true
    }

    override fun hashCode(): Int {
        return expr.hashCode()
    }
}