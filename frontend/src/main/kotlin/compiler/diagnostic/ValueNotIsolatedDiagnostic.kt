package compiler.diagnostic

import compiler.diagnostic.rendering.CellBuilder
import compiler.lexer.Span

/**
 * An `own` object must not hold anything that can be changed from outside, or it could be observed in different states
 * after it is frozen. So only values that are isolated can be put into one: values that are `const` throughout, and
 * `own` values that are handed over.
 */
class ValueNotIsolatedDiagnostic(
    val reason: Reason,
    span: Span,
    /** why the value is not isolated, see [compiler.binding.expression.BoundExpression.notIsolatedBecause] */
    val becauseOf: List<SourceHint> = emptyList(),
) : Diagnostic(
    Severity.ERROR,
    "This value is neither const throughout nor an own value that is handed over, ${reason.consequence}. It could then be changed from outside the own object, even after that is frozen.",
    span,
) {
    context(builder: CellBuilder)
    override fun renderBody() {
        with(builder) {
            sourceHints(
                listOf(SourceHint(span, severity = severity, relativeOrderMatters = becauseOf.isNotEmpty()))
                    + becauseOf.map { it.copy(relativeOrderMatters = true) }
            )
        }
    }

    sealed interface Reason {
        val consequence: String

        /** the value is assigned to a member variable of an own object */
        data object StoredInOwnObject : Reason {
            override val consequence = "so it cannot be stored in an own object"
        }

        /**
         * the value is passed to a function along with an own object that the function may change, so it may store
         * the value in that object
         */
        data class PassedAlongsideOwnObject(val ownObjectDescription: String) : Reason {
            override val consequence = "so it cannot be passed along with $ownObjectDescription, which is own and can be changed by the function: it could store this value there"
        }
    }
}
