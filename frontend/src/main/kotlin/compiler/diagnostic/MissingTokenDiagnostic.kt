package compiler.diagnostic

import compiler.lexer.Span
import compiler.lexer.Token

/**
 * Reported when the parser encounters the EOI (aka EOF) when the current rule requires more tokens.
 */
class MissingTokenDiagnostic(
    val expected: Token,
    span: Span
) : Diagnostic(Severity.ERROR, "Unexpected EOI, expecting ${expected.toStringWithoutLocation()}", span)