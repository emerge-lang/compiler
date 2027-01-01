package compiler.diagnostic

import compiler.binding.BoundVariable
import compiler.lexer.Span

class MissingVariableTypeDiagnostic(
    val kind: BoundVariable.Kind,
    val variableName: String,
    declaredAt: Span,
) : Diagnostic(
    Severity.ERROR,
    "The type of ${kind.readableKindName} ${variableName.quoteIdentifier()} must be explicitly declared.",
    declaredAt,
)