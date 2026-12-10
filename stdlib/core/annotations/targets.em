package emerge.core.annotations

// The kinds of declarations and code an annotation can be put on. An annotation class lists the ones it may be used
// on in its Annotatable annotation, e.g. #[Annotatable([ClassTarget, FunctionTarget])].

export atom ClassTarget
export atom InterfaceTarget
export atom AtomTarget
// top-level functions and member functions
export atom FunctionTarget
export atom ConstructorTarget
export atom DestructorTarget
// member variables, including decorated ones
export atom MemberVariableTarget
export atom GlobalVariableTarget
// parameters of functions
export atom ParameterTarget
// a statement in a block of code. An annotation in front of the declaration of a local variable applies to that
// statement.
export atom StatementTarget

export typealias AnnotationTarget = ClassTarget | InterfaceTarget | AtomTarget | FunctionTarget | ConstructorTarget | DestructorTarget | MemberVariableTarget | GlobalVariableTarget | ParameterTarget | StatementTarget
