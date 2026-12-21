package compiler.diagnostic

import compiler.lexer.Span

/**
 * A value that is part of an `own` object graph can only be borrowed from it: an alias kept elsewhere could change it
 * from outside the graph, even after the graph is frozen.
 */
class OwnDerivedValueCapturedDiagnostic(
    val ownObjectDescription: String,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    "This value is part of $ownObjectDescription, which is own, so it can only be borrowed. Capturing it would let it be changed from outside of $ownObjectDescription, even after that is frozen.",
    span,
)
