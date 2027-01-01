package compiler.diagnostic

import compiler.ast.VariableDeclaration

data class MultipleParameterDeclarationsDiagnostic(
    val firstDeclaration: VariableDeclaration,
    val additionalDeclaration: VariableDeclaration
) : Diagnostic(
    Severity.ERROR,
    "Parameter ${additionalDeclaration.name.value} has already been declared in ${firstDeclaration.span.fileLineColumnText}",
    additionalDeclaration.declaredAt
) {
    override fun toString() = super.toString()
}