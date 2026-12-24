package compiler.binding.misc_ir

import compiler.ast.type.TypeMutability
import compiler.binding.IrCodeChunkImpl
import compiler.binding.type.BoundTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrType

/**
 * Whether the backend may have to convert a value of this type to use it as a value of type [other], e.g. box a `S32` to
 * use it as an `Any` or a `S32?`. How values are represented is up to the backend, so this is the case for all types that
 * differ in more than their mutability.
 *
 * Such a conversion can create an object, so the converted value has to be owned, see [IrCreateTemporaryValue.type].
 */
internal fun BoundTypeReference.mayNeedConversionTo(other: BoundTypeReference): Boolean {
    if (this.isNonNullableNothing) {
        // there never is a value
        return false
    }

    return this.withMutability(TypeMutability.READONLY) != other.withMutability(TypeMutability.READONLY)
}

/**
 * @param value holds a reference that is owned by the code this is used in; the ownership moves to the returned temporary
 */
internal fun convertOwnedValue(value: IrCreateTemporaryValue, targetType: IrType): IrCreateTemporaryValue {
    return IrCreateTemporaryValueImpl(
        IrImplicitEvaluationExpressionImpl(IrCodeChunkImpl(emptyList()), IrTemporaryValueReferenceImpl(value)),
        targetType,
    )
}
