package compiler.diagnostic

import compiler.diagnostic.rendering.CellBuilder

/**
 * Reported when a value of type [returnedType] is returned from a context where a return type of [expectedReturnType]
 * is expected and the types are not compatible.
 */
class ReturnTypeMismatchDiagnostic(private val base: ValueNotAssignableDiagnostic) : Diagnostic(
    base.severity,
    base.message,
    base.span,
) {
    context(builder: CellBuilder)    
    override fun renderMessage() {
        with(builder) {
            text(message)
            horizontalLayout {
                column {
                    text("declared return type is")
                    text("got a value of type")
                }
                column {
                    text(base.targetType.toString())
                    text(base.sourceType.toString())
                }
            }
        }
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is ReturnTypeMismatchDiagnostic) return false

        if (base != other.base) return false

        return true
    }

    override fun hashCode(): Int {
        return base.hashCode()
    }
}