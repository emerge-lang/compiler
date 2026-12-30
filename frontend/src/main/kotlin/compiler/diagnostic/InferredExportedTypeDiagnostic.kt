package compiler.diagnostic

import compiler.binding.DefinitionWithVisibility
import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.EmergeConstants

class InferredExportedTypeDiagnostic(
    val element: DefinitionWithVisibility,
    val inferredType: BoundTypeReference,
    declaredAt: Span,
) : Diagnostic(
    Severity.WARNING,
    "The type of ${element.toStringForErrorMessage()} is inferred, although it is exported. A change to its implementation " +
        "can change the type. That may make future versions of this module incompatible with code that uses it. Consider declaring the " +
        "type explicitly; it is $inferredType.",
    declaredAt,
) {
    override val suppressionKey get() = EmergeConstants.CoreModule.Annotations.INFERRED_EXPORTED_TYPE_WARNING_NAME
}
