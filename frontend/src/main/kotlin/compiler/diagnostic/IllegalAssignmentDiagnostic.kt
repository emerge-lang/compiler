package compiler.diagnostic

import compiler.binding.BoundAssignmentStatement

class IllegalAssignmentDiagnostic(
    message: String,
    val statement: BoundAssignmentStatement<*>,
) : Diagnostic(
    Severity.ERROR,
    message,
    statement.declaration.assignmentOperatorToken.span,
)