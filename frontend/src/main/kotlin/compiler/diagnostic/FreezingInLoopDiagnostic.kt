package compiler.diagnostic

import compiler.ast.VariableDeclaration
import compiler.lexer.Span

/**
 * Using an `own` value as `const` freezes it. In a loop, the next iteration would still treat it as `own`: the
 * repetition isn't modelled for this.
 */
class FreezingInLoopDiagnostic(
    val variable: VariableDeclaration,
    val freezingAt: Span,
) : Diagnostic(
    Severity.ERROR,
    "This usage of variable ${variable.name.value} as const freezes it. This code can execute more than once, but an own value can only be frozen once.",
    freezingAt,
) {
    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is FreezingInLoopDiagnostic) return false
        return freezingAt == other.freezingAt
    }

    override fun hashCode(): Int = 31 * freezingAt.hashCode() + javaClass.hashCode()
}
