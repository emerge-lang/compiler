package compiler.diagnostic

import compiler.lexer.Span

/**
 * Reported on generic modifier *errors*, e.g. when
 * * incompatible modifiers are present (declared or implicit) on the same element, e.g. the type `mutable Int`:
 *   explicit `mutable` is not compatible with implicit `immutable`
 */
class ModifierErrorDiagnostic(
    message: String,
    location: Span
) : Diagnostic(Severity.ERROR, message, location)