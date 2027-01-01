package compiler.diagnostic

import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.diagnostic.rendering.CellBuilder

class DuplicateBaseTypeMemberDiagnostic(
    val typeDef: BoundBaseType,
    val duplicates: Set<BoundBaseTypeMemberVariable>
) : Diagnostic(
    Severity.ERROR,
    "Member ${duplicates.iterator().next().name} declared multiple times",
    typeDef.declaration.declaredAt,
) {
    context(builder: CellBuilder)    
    override fun renderBody() {
        with(builder) {
            sourceHints(duplicates.map {
                SourceHint(it.entryDeclaration.span, severity = severity)
            })
        }
    }
}