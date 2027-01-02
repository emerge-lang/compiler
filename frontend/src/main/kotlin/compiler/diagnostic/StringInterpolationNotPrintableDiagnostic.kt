package compiler.diagnostic

import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span

class StringInterpolationNotPrintableDiagnostic(
    val receiverType: BoundTypeReference?,
    location: Span,
) : Diagnostic(
    Severity.ERROR,
    "Cannot interpolate a value of type ${receiverType ?: "<unknown>"}; no applicable printTo function was found",
    location,
)
