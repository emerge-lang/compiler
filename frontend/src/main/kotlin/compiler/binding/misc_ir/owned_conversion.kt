package compiler.binding.misc_ir

import compiler.ast.type.TypeMutability
import compiler.binding.expression.BoundExpression
import compiler.binding.type.BoundTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrConvertOwnedValueExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference
import io.github.tmarsteel.emerge.backend.api.ir.IrType

/*
 * The frontend decides who owns a value, the backend decides how values are represented. These two meet where a value
 * is used as one of another type, because a different representation can be a different object. The rule is:
 *
 *     converting a value to another type may create an object, so the converted value is always owned (= reference
 *     counted), and never anchored; see IrConvertOwnedValueExpression.
 *
 * It matters for expressions that evaluate to the result of a nested expression, but as another type. What
 * assignments, returns and invocations have to convert is entirely up to the backend.
 */

/**
 * Whether a value of this type has to be converted to be used as one of type [target]. The frontend doesn't know how the
 * types are represented, so this is the case for all types that differ in more than their mutability.
 */
private fun BoundTypeReference.needsConversionTo(target: BoundTypeReference): Boolean {
    if (this.isNonNullableNothing) {
        // there never is a value
        return false
    }

    return this.withMutability(TypeMutability.READONLY) != target.withMutability(TypeMutability.READONLY)
}

private fun BoundExpression<*>.resultNeedsConversionTo(target: BoundTypeReference?): Boolean {
    return target != null && type?.needsConversionTo(target) == true
}

/**
 * @return [BoundExpression.isEvaluationResultReferenceCounted] for an expression of type [resultType] that evaluates to
 * the result of one of [sources]. If `true`, all the sources have to be made owned, see [buildResultAs].
 */
internal fun isResultOfAnyReferenceCounted(resultType: BoundTypeReference?, vararg sources: BoundExpression<*>): Boolean {
    return sources.any { it.isEvaluationResultReferenceCounted || it.resultNeedsConversionTo(resultType) }
}

/**
 * @return [BoundExpression.isEvaluationResultAnchored] for an expression of type [resultType] that evaluates to the
 * result of one of [sources]
 */
internal fun isResultOfAnyAnchored(resultType: BoundTypeReference?, vararg sources: BoundExpression<*>): Boolean {
    return sources.all { it.isEvaluationResultAnchored && !it.resultNeedsConversionTo(resultType) }
}

/**
 * @param code to be executed after the original temporary was created
 * @param temporary holds the final result
 */
internal class IrResultAs(val code: List<IrExecutable>, val temporary: IrCreateTemporaryValue)

/**
 * Use the result of [source], as held by [temporary], as a value of type [targetType].
 * @param targetType if null, the value is used as the type it has
 * @param assureOwned whether the result has to be owned. Must be `true` if [isResultOfAnyReferenceCounted] is.
 */
internal fun buildResultAs(
    source: BoundExpression<*>,
    temporary: IrCreateTemporaryValue,
    targetType: BoundTypeReference?,
    assureOwned: Boolean,
): IrResultAs {
    check(assureOwned || !isResultOfAnyReferenceCounted(targetType, source)) {
        "Reference counting bug: the result of a ${source::class.simpleName} is reference counted, but the code using it isn't aware."
    }

    val code = ArrayList<IrExecutable>(2)
    if (assureOwned && !source.isEvaluationResultReferenceCounted) {
        code.add(IrCreateStrongReferenceStatementImpl(temporary))
    }
    if (!source.resultNeedsConversionTo(targetType)) {
        return IrResultAs(code, temporary)
    }

    val converted = convertOwnedValue(temporary, targetType!!.toBackendIr())
    code.add(converted)
    return IrResultAs(code, converted)
}

/**
 * @param value holds a reference that is owned by the code this is used in; the ownership moves to the returned temporary
 */
internal fun convertOwnedValue(value: IrCreateTemporaryValue, targetType: IrType): IrCreateTemporaryValue {
    return IrCreateTemporaryValueImpl(IrConvertOwnedValueExpressionImpl(IrTemporaryValueReferenceImpl(value), targetType))
}

private class IrConvertOwnedValueExpressionImpl(
    override val value: IrTemporaryValueReference,
    override val evaluatesTo: IrType,
) : IrConvertOwnedValueExpression
