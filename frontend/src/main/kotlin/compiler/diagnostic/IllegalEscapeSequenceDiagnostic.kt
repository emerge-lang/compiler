package compiler.diagnostic

import compiler.lexer.Span

class IllegalEscapeSequenceDiagnostic(
    val reason: String,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    "Illegal escape sequence: $reason",
    span,
)
