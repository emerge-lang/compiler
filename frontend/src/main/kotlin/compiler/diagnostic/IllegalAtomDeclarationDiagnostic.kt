package compiler.diagnostic

import compiler.lexer.Span

class IllegalAtomDeclarationDiagnostic(
    message: String,
    span: Span,
) : Diagnostic(Severity.ERROR, message, span)
