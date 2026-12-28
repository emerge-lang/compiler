package emerge.core.annotations

// a side effect (other than reading) in the condition of an if, while, do-while or when.
export atom SideEffectInCondition

// the type of an exported function or variable is not declared, so it depends on the implementation.
export atom InferredExportedType

// The warnings that can be suppressed with Suppress.
export typealias CompilerWarning = SideEffectInCondition | InferredExportedType

// Suppresses the given warning in the annotated statement or declaration, including all code nested in it. To suppress multiple
// warnings, repeat the annotation. Errors cannot be suppressed.
//
// The compiler reads the warning from the annotation, so it must be written as Suppress(<the atom>).
#[Annotatable([StatementTarget, FunctionTarget, GlobalVariableTarget, MemberVariableTarget])]
export class Suppress {
    export warning: CompilerWarning = init
}
