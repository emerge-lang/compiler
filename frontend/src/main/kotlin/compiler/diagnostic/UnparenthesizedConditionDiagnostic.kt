package compiler.diagnostic

import compiler.ast.Expression

class UnparenthesizedConditionDiagnostic(
    val condition: Expression,
) : Diagnostic(
    Severity.INFO,
    "Parentheses around this condition would make it easier to see where it ends, as the entire `if` is on a single line",
    condition.span,
)
