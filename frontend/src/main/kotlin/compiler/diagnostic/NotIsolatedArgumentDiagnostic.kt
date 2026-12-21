package compiler.diagnostic

import compiler.diagnostic.rendering.CellBuilder
import compiler.lexer.Span

/**
 * Explains why a constructor, an intrinsic function or an array literal gives a `mut` value rather than an `own` one:
 * the value consists of something that isn't isolated, so it could be changed from outside even if the result were
 * frozen.
 */
class NotIsolatedArgumentDiagnostic(
    resultDescription: String,
    span: Span,
    /** why the value at [span] is not isolated, see [compiler.binding.expression.BoundExpression.notIsolatedBecause] */
    val becauseOf: List<SourceHint> = emptyList(),
) : Diagnostic(
    Severity.INFO,
    "This is neither const throughout nor an own value that is handed over, so $resultDescription is mut, not own.",
    span,
) {
    context(builder: CellBuilder)
    override fun renderBody() {
        with(builder) {
            sourceHints(
                listOf(SourceHint(span, severity = severity, relativeOrderMatters = becauseOf.isNotEmpty()))
                    + becauseOf.map { it.copy(relativeOrderMatters = true) }
            )
        }
    }
}
