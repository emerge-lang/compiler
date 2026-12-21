package compiler.diagnostic

import compiler.ast.VariableDeclaration
import compiler.diagnostic.rendering.CellBuilder
import compiler.lexer.Span

/**
 * An `own` value that was used as `const` is frozen: something may hold on to it as `const` now, so it must never be
 * changed again, nor be handed out as `own`.
 */
class FrozenVariableUsedAsMutableDiagnostic(
    val variable: VariableDeclaration,
    val usageAt: Span,
    val frozenAt: Span,
) : Diagnostic(
    Severity.ERROR,
    "Variable ${variable.name.value} is frozen: it was used as const before, so it cannot be used as mut or own any more.",
    usageAt,
) {
    context(builder: CellBuilder)
    override fun renderBody() {
        with(builder) {
            sourceHints(
                SourceHint(
                    frozenAt,
                    "variable ${variable.name.value} is used as const here, which freezes it",
                    relativeOrderMatters = true,
                    severity = Severity.INFO
                ),
                SourceHint(
                    usageAt,
                    "usage as mut or own after it is frozen",
                    relativeOrderMatters = true,
                    severity = Severity.ERROR
                ),
            )
        }
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is FrozenVariableUsedAsMutableDiagnostic) return false
        return variable == other.variable && usageAt == other.usageAt
    }

    override fun hashCode(): Int = 31 * usageAt.hashCode() + variable.hashCode()
}
