package emerge.core.annotations

// a side effect (other than reading) in the condition of an if, while, do-while or when.
export atom SideEffectInCondition

// The warnings that can be suppressed with Suppress.
export typealias CompilerWarning = SideEffectInCondition

// Suppresses the given warning in the annotated statement, including all code nested in it. To suppress multiple
// warnings, repeat the annotation. Errors cannot be suppressed.
//
// The compiler reads the warning from the annotation, so it must be written as Suppress(<the atom>).
#[Annotatable([StatementTarget])]
export class Suppress {
    export warning: CompilerWarning = init
}
