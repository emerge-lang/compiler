package compiler.diagnostic

import compiler.lexer.IdentifierToken

/**
 * Reported when a type is referred to where a value is expected, e.g. `someFunction(SomeClass)`.
 */
class TypeNotAValueDiagnostic(
    val reference: IdentifierToken,
) : Diagnostic(
    Severity.ERROR,
    "${reference.value} is a type, not a value",
    reference.span,
)
