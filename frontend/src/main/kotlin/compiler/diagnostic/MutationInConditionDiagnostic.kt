package compiler.diagnostic

import compiler.binding.impurity.Impurity
import io.github.tmarsteel.emerge.common.EmergeConstants

class MutationInConditionDiagnostic(
    val impurity: Impurity,
) : Diagnostic(
    Severity.WARNING,
    "This operation is mutating state in a condition.",
    impurity.span,
) {
    override val suppressionKey get() = EmergeConstants.CoreModule.Annotations.SIDE_EFFECT_IN_CONDITION_WARNING_NAME
}
