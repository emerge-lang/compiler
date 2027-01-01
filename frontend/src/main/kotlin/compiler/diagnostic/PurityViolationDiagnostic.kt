package compiler.diagnostic

import compiler.binding.BoundAnnotation
import compiler.binding.BoundFunction
import compiler.binding.basetype.BoundClassConstructor
import compiler.binding.impurity.Impurity
import compiler.diagnostic.rendering.CellBuilder

data class PurityViolationDiagnostic(
    val impurity: Impurity,
    val boundary: SideEffectBoundary,
) : Diagnostic(
    Severity.ERROR,
    boundary.getMessage(impurity),
    impurity.span,
) {
    context(builder: CellBuilder)    
    override fun renderBody() {
        with(builder) {
            val impurityHints = impurity.sourceHints
            if (impurityHints.isEmpty()) {
                super.renderBody()
                return
            }

            sourceHints(impurityHints)
        }
    }

    sealed class SideEffectBoundary {
        abstract fun getMessage(impurity: Impurity): String

        data class Annotation(val annotation: BoundAnnotation) : SideEffectBoundary() {
            override fun getMessage(impurity: Impurity): String {
                return "An annotation cannot refer to state outside of itself; ${impurity.describe()} does."
            }
        }
    }
}