package compiler.diagnostic

import compiler.lexer.Span

/**
 * An error that results from another one. These should not be shown to an end-user because - assuming the compiler
 * acts as designed - there is another diagnostic with [Diagnostic.Severity.ERROR] that describes the root cause.
 * Use this class only if the consecutive error is sever and will likely cause further issues (e.g. because crucial
 * information is missing)
 */
class ConsecutiveFaultDiagnostic(
    message: String,
    span: Span = Span.UNKNOWN
) : Diagnostic(Severity.CONSECUTIVE, message, span)