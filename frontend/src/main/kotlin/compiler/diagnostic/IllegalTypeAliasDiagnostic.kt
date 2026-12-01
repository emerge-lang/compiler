package compiler.diagnostic

import compiler.lexer.Span

class IllegalTypeAliasDiagnostic(
    message: String,
    span: Span,
) : Diagnostic(Severity.ERROR, message, span)
