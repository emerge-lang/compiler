package emerge.core

import emerge.core.annotations.*

/// Marks types that can be annotations or can be stored in an annotation. The compiler will verify that all members
/// of annotated classes are core scalars, strings, atoms, unions of atoms or const arrays of those. [targets] lists
/// what the annotation can be put on, see emerge.core.annotations.AnnotationTarget. The compiler reads the targets
/// from the annotation, so it must be written as Annotatable([<atoms>]).
/// To be extended in the future so that annotations can be cycle-free object trees.
#[Annotatable([ClassTarget, AtomTarget])]
export class Annotatable {
    export targets: const Array<AnnotationTarget> = init
}
