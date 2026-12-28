package compiler.diagnostic

import compiler.ast.Expression

class StringLiteralIndexOutOfBoundsDiagnostic(
    val indexExpression: Expression,
    val nCodepoints: Int,
) : Diagnostic(
    Severity.ERROR,
    "This index is out of bounds, the string has $nCodepoints codepoint${if (nCodepoints == 1) "" else "s"}",
    indexExpression.span,
)
