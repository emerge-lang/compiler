package compiler.diagnostic

import compiler.lexer.Span

/**
 * Explains why a constructor, an intrinsic function or an array literal gives a `mut` value rather than an `own` one:
 * the value consists of something that isn't isolated, so it could be changed from outside even if the result were
 * frozen.
 */
class NotIsolatedArgumentDiagnostic(
    resultDescription: String,
    span: Span,
) : Diagnostic(
    Severity.INFO,
    "This is neither const throughout nor an own value that is handed over, so $resultDescription is mut, not own.",
    span,
)
