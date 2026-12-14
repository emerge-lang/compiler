package compiler.diagnostic

import compiler.lexer.Span

/**
 * A mutability parameter (`^m`) stands for a mutability, not a type: it can be written where a mutability keyword can,
 * and a mutability is its type argument.
 */
class MutabilityParameterMisuseDiagnostic(
    reason: String,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    reason,
    span,
)
