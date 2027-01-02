package compiler.diagnostic

import compiler.ast.AstImportDeclaration
import compiler.diagnostic.rendering.CellBuilder

data class RedundantImportsDiagnostic(
    val imports: List<AstImportDeclaration>,
    val commonSimpleName: String,
) : Diagnostic(
    Severity.INFO,
    "These imports are redundant, they all import the same element ${commonSimpleName.quoteIdentifier()}",
    imports.first().declaredAt,
) {
    context(builder: CellBuilder)    
    override fun renderBody() {
        with(builder) {
            sourceHints(*imports.flatMap { import ->
                import.symbols
                    .filter { import.localName(it) == commonSimpleName }
                    .map { SourceHint(import.localNameToken(it).span, null, severity = severity) }
            }.toTypedArray())
        }
    }
}