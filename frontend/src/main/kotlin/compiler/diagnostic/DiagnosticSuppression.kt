package compiler.diagnostic

import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * Suppresses [Diagnostic]s by their [Diagnostic.suppressionKey], e.g. for a statement annotated with `Suppress`.
 * Use [wrap] to obtain a [Diagnosis] that drops suppressed findings. Findings that cannot be suppressed (no
 * [Diagnostic.suppressionKey], or more severe than [Diagnostic.Severity.WARNING]) are passed on immediately; the others
 * are held back until [setSuppressedTypesAndDrain] has been called.
 */
class DiagnosticSuppression {
    private var suppressedTypes: Set<CanonicalElementName.BaseType>? = null
    private val heldBack = ArrayList<Pair<Diagnosis, Diagnostic>>()

    fun wrap(diagnosis: Diagnosis): Diagnosis = SuppressingDiagnosis(diagnosis)

    /**
     * Must be called exactly once. Findings held back until now are passed on unless they are suppressed.
     */
    fun setSuppressedTypesAndDrain(types: Set<CanonicalElementName.BaseType>) {
        check(suppressedTypes == null) { "suppressed types already set" }
        suppressedTypes = types
        heldBack.forEach { (diagnosis, finding) ->
            if (finding.suppressionKey !in types) {
                diagnosis.add(finding)
            }
        }
        heldBack.clear()
    }

    private inner class SuppressingDiagnosis(private val delegate: Diagnosis) : Diagnosis {
        override val nErrors: ULong get() = delegate.nErrors

        override fun add(finding: Diagnostic) {
            val key = finding.suppressionKey
            if (key == null || finding.severity > Diagnostic.Severity.WARNING) {
                delegate.add(finding)
                return
            }

            val localSuppressedTypes = suppressedTypes
            if (localSuppressedTypes == null) {
                heldBack.add(Pair(delegate, finding))
                return
            }

            if (key !in localSuppressedTypes) {
                delegate.add(finding)
            }
        }

        override fun hasSameDrainAs(other: Diagnosis): Boolean {
            return when (other) {
                this -> true
                is SuppressingDiagnosis -> delegate.hasSameDrainAs(other.delegate)
                else -> delegate.hasSameDrainAs(other)
            }
        }
    }
}
