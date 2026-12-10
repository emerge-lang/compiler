package compiler.binding

import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import io.github.tmarsteel.emerge.common.CanonicalElementName

class BoundAnnotationSet(
    val annotations: List<BoundAnnotation>,
    subjectGetter: () -> AnnotationSubject,
) : SemanticallyAnalyzable {
    val subject by lazy(subjectGetter)

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        annotations.forEach { it.semanticAnalysisPhase1(diagnosis) }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        annotations.forEach { it.semanticAnalysisPhase2(diagnosis) }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        annotations.forEach { it.semanticAnalysisPhase3(diagnosis) }
    }

    /**
     * The diagnostics suppressed by `Suppress` annotations in this set, see [BoundAnnotation.getSuppressedDiagnosticTypes].
     * Available after phase 2.
     */
    val suppressedDiagnosticTypes: Set<CanonicalElementName.BaseType>
        get() = annotations.flatMapTo(HashSet()) { it.getSuppressedDiagnosticTypes() ?: emptySet() }

    /**
     * The targets declared by an `Annotatable` annotation in this set, see [BoundAnnotation.getAnnotationTargets].
     * `null` if there is no such annotation or it cannot be interpreted. Available after phase 2.
     */
    val annotationTargets: Set<CanonicalElementName.BaseType>?
        get() = annotations.firstNotNullOfOrNull { it.getAnnotationTargets() }

    fun anyOfType(typeName: CanonicalElementName) = annotations.any {
        val type = it.type as? RootResolvedTypeReference ?: return@any false
        type.baseType.canonicalName == typeName
    }
}