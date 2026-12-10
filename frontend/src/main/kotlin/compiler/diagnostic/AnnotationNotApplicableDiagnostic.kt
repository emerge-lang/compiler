package compiler.diagnostic

import compiler.ast.AstAnnotation
import io.github.tmarsteel.emerge.common.CanonicalElementName

class AnnotationNotApplicableDiagnostic(
    val annotation: AstAnnotation,
    val annotationType: CanonicalElementName.BaseType,
    val target: CanonicalElementName.BaseType,
    val allowedTargets: Set<CanonicalElementName.BaseType>,
) : Diagnostic(
    Severity.ERROR,
    run {
        val describedTarget = describeTarget(target)
        var message = "Annotation $annotationType cannot be put on $describedTarget."
        message += if (allowedTargets.isEmpty()) {
            " It cannot be put on anything."
        } else {
            " It can only be put on: ${allowedTargets.joinToString(transform = ::describeTarget)}"
        }
        message
    },
    annotation.span,
)

/** e.g. `MemberVariableTarget` -> `member variable` */
private fun describeTarget(target: CanonicalElementName.BaseType): String {
    return target.simpleName
        .removeSuffix("Target")
        .replace(Regex("(?<=[a-z])(?=[A-Z])"), " ")
        .lowercase()
}
