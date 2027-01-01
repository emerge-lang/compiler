package compiler.diagnostic

import compiler.binding.BoundDeclaredFunction

/**
 * Reported when [function] does not return or throw on all execution paths *and* implicit returns cannot be inferred
 * (returnType != Unit).
 */
class UncertainTerminationDiagnostic(val function: BoundDeclaredFunction) : Diagnostic(
    Severity.ERROR,
    "Function ${function.canonicalName} does not terminate (return or throw) on all possible execution paths.",
    function.declaredAt
) {
    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is UncertainTerminationDiagnostic) return false

        if (function != other.function) return false

        return true
    }

    override fun hashCode(): Int {
        return function.hashCode()
    }
}