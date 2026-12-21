package compiler.diagnostic

import compiler.binding.BoundFunction
import compiler.binding.BoundVariable
import compiler.diagnostic.rendering.CellBuilder

/**
 * A function without a body that returns `own` gives an `own` value only if everything it is passed is isolated, see
 * [NotIsolatedArgumentDiagnostic]. This one has a parameter that can never take an isolated value, so it gives a `mut`
 * value for every call there can ever be: the `own` in its return type is a promise it cannot keep.
 */
class OwnResultNeverIsolatedDiagnostic(
    val function: BoundFunction,
    val parameter: BoundVariable,
) : Diagnostic(
    Severity.WARNING,
    "No value for ${parameter.name} is ever isolated: it is borrowed, so an own value given for it isn't handed over, " +
        "and nothing that is const throughout can be assigned to ${parameter.typeAtDeclarationTime}. " +
        "${function.name} therefore gives a mut value for every call, never an own one; declare ${parameter.name} capture, or return mut.",
    parameter.declaration.declaredAt,
) {
    context(builder: CellBuilder)
    override fun renderBody() {
        with(builder) {
            sourceHints(
                SourceHint(parameter.declaration.declaredAt, "no value for this parameter is ever isolated", severity = severity),
                SourceHint(function.returnType?.span ?: function.declaredAt, "so this own value cannot be delivered"),
            )
        }
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is OwnResultNeverIsolatedDiagnostic) return false
        return span == other.span
    }

    override fun hashCode(): Int = 31 * span.hashCode() + javaClass.hashCode()
}
