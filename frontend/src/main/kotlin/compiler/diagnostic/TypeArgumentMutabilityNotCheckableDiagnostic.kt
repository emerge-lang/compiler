package compiler.diagnostic

import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span

/** see [compiler.binding.type.firstTypeArgumentNotCheckableAtRuntime] */
class TypeArgumentMutabilityNotCheckableDiagnostic(
    val typeArgument: BoundTypeReference,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    "The type argument $typeArgument cannot be checked: objects don't know whether they own or refer to what they hold, and what they own may have been frozen along with them. A type check or cast can only give ref type arguments that are read or const.",
    span,
)
