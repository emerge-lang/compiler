package compiler.diagnostic

import compiler.lexer.Span

/** Reported when a type cannot be inferred. */
class TypeDeductionErrorDiagnostic(
    message: String,
    location: Span
) : Diagnostic(Severity.ERROR, message, location)