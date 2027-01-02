package compiler.diagnostic

import compiler.InternalCompilerError
import compiler.ast.type.TypeMutability
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.ErroneousType
import compiler.binding.type.TypeUnification
import compiler.binding.type.TypeVariableNotUnderInferenceException
import compiler.binding.type.isAssignableTo
import compiler.diagnostic.rendering.CellBuilder
import compiler.lexer.Span

/**
 * Reported when a value of tye [sourceType] is to be written to a storage of type [targetType] and the types
 * are not compatible.
 */
open class ValueNotAssignableDiagnostic(
    /** The type of the storage area a value is to be written to; in an assignment its the type of the target variable */
    val targetType: BoundTypeReference,

    /** The type of the value that is to be written; in an assignments its the type of the expression to be written to a variable */
    val sourceType: BoundTypeReference,

    val reason: String,

    assignmentLocation: Span
) : Diagnostic(
    if (targetType is ErroneousType || sourceType is ErroneousType) Severity.CONSECUTIVE else Severity.ERROR,
    "Type mismatch: $reason",
    assignmentLocation
) {
    private var typeRenderingContext: TypeUnification? = null

    /** Returns a copy with the same logical diagnostic, but with settled bindings used in the rendered type summary. */
    internal fun withTypeRenderingContext(context: TypeUnification): ValueNotAssignableDiagnostic {
        return ValueNotAssignableDiagnostic(targetType, sourceType, reason, span).also {
            it.typeRenderingContext = context
        }
    }

    val simplifiedMessage: String? get() {
        val mutabilityUnconflictedSourceType = sourceType.withMutability(targetType.mutability)
        try {
            if (!(mutabilityUnconflictedSourceType isAssignableTo targetType)) {
                // error due to more than mutability => standard message is fine
                return null
            }
        }
        catch (ex: TypeVariableNotUnderInferenceException) {
            // the necessary context to reason about the types is gone
            return null
        }

        if (sourceType.mutability.isAssignableTo(targetType.mutability)) {
            return null
        }

        when (sourceType.mutability) {
            TypeMutability.MUTABLE -> when (targetType.mutability) {
                TypeMutability.IMMUTABLE -> return "A const value is needed here, this one is mut."
                TypeMutability.OWN -> return "An own value is needed here, this one is mut."
                TypeMutability.READONLY,
                TypeMutability.MUTABLE -> throw InternalCompilerError("This should not have happened")
            }
            TypeMutability.READONLY -> when (targetType.mutability) {
                TypeMutability.MUTABLE -> return "Cannot mutate this value, this is a read reference."
                TypeMutability.OWN -> return "An own value is needed here; this is a read reference."
                TypeMutability.READONLY -> throw InternalCompilerError("This should not have happened")
                TypeMutability.IMMUTABLE -> return "A const value is needed here. This is a read reference, immutability is not guaranteed."
            }
            TypeMutability.IMMUTABLE -> when (targetType.mutability) {
                TypeMutability.MUTABLE -> return "Cannot mutate this value. In fact, this is an const value."
                TypeMutability.OWN -> return "An own value is needed here, this one is const."
                TypeMutability.READONLY,
                TypeMutability.IMMUTABLE -> throw InternalCompilerError("This should not have happened")
            }
            TypeMutability.OWN -> throw InternalCompilerError("This should not have happened")
        }
    }

    override val message: String get() = simplifiedMessage ?: super.message

    context(builder: CellBuilder)    
    override fun renderMessage() {
        val renderedTarget = typeRenderingContext?.renderTypeForDiagnostic(targetType) ?: targetType.toString()
        val renderedSource = typeRenderingContext?.renderTypeForDiagnostic(sourceType) ?: sourceType.toString()
        with(builder) {
            text(message)
            horizontalLayout {
                column {
                    text("Required:")
                    text("Found:")
                }
                column {
                    text(renderedTarget)
                    text(renderedSource)
                }
            }
        }
    }
}

/**
 * [wrap]s a type mismatch into a more specific diagnostic; any other error, e.g. a [CyclicSubtypeCheckDiagnostic],
 * stays as it is
 */
inline fun Diagnostic.wrapIfMismatch(wrap: (ValueNotAssignableDiagnostic) -> Diagnostic): Diagnostic =
    if (this is ValueNotAssignableDiagnostic) wrap(this) else this