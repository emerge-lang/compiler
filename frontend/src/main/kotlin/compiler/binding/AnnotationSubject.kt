package compiler.binding

import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * Something annotations can be written on, see [BoundAnnotation.subject].
 */
interface AnnotationSubject {
    /**
     * The canonical name of the atom from [EmergeConstants.CoreModule.Annotations] that describes what kind of
     * subject this is; an annotation is applicable to this subject iff its class lists this target in its
     * `Annotatable` annotation. `null` if annotations are not allowed on this subject at all.
     */
    val annotationTarget: CanonicalElementName.BaseType?
}
