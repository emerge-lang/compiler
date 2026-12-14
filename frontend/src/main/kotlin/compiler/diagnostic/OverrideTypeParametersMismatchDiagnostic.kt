package compiler.diagnostic

import compiler.lexer.Span

/**
 * An override declares type parameters that don't match those of the function it overrides, by position: their
 * number, which are mutability parameters, or a bound that takes less than the one on the overridden function.
 */
class OverrideTypeParametersMismatchDiagnostic(
    reason: String,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    reason,
    span,
)
