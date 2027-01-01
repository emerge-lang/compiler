package compiler.diagnostic

import compiler.ast.AstFunctionAttribute

/**
 * Reported when modifiers on a declaration:
 * * cover the same aspect more than once (e.g. readonly + pure)
 * * state a fact that is assured by other means (e.g. abstract functions in interfaces)
 */
class ModifierInefficiencyDiagnostic(message: String, attributes: Collection<AstFunctionAttribute>) : MultiFunctionAttributeDiagnostic(
    Severity.INFO,
    message,
    attributes,
)