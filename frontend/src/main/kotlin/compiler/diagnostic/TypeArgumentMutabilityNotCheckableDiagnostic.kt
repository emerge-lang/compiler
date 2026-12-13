package compiler.diagnostic

import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span

/** see [compiler.binding.type.firstTypeArgumentNotCheckableAtRuntime] */
class TypeArgumentMutabilityNotCheckableDiagnostic(
    val typeArgument: BoundTypeReference,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    "The type argument $typeArgument cannot be checked: objects don't know the mutability of the references they hold. A type check or cast can only give read type arguments.",
    span,
)
