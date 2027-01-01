package compiler.diagnostic

import compiler.ast.AstFunctionAttribute

class ConflictingFunctionAttributesDiagnostic(attributes: Collection<AstFunctionAttribute>) : MultiFunctionAttributeDiagnostic(
    Severity.ERROR,
    "These attributes conflict each other",
    attributes,
)