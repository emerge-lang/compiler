package compiler.diagnostic

import compiler.ast.VariableDeclaration
import compiler.diagnostic.rendering.CellBuilder

/**
 * Reported when a variable is declared within a context where a variable with the same name
 * already exists and cannot be shadowed.
 */
data class MultipleVariableDeclarationsDiagnostic(
    val originalDeclaration: VariableDeclaration,
    val additionalDeclaration: VariableDeclaration
) : Diagnostic(
    Severity.ERROR,
    run {
        var msg = "Variable ${additionalDeclaration.name.value} has already been declared."
        if (originalDeclaration.isReAssignable) {
            msg += " Write set ${originalDeclaration.name.value} = ... to assign a new value to a variable."
        }
        msg
    },
    additionalDeclaration.span
) {
    context(builder: CellBuilder)
    override fun renderBody() {
        builder.sourceHints(
            SourceHint(originalDeclaration.span, "originally declared here", relativeOrderMatters = true, severity = Severity.INFO),
            SourceHint(additionalDeclaration.span, "declared again here", relativeOrderMatters = true, severity = severity),
        )
    }
}