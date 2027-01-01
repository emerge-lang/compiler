package compiler.diagnostic

import compiler.lexer.Span

/** Reported on incorrect simple literals (e.g. numeric) */
class ErroneousLiteralExpressionDiagnostic(
    message: String,
    span: Span
) : Diagnostic(
    Severity.ERROR,
    message,
    span
)