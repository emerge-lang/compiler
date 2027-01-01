package io.github.tmarsteel.emerge.backend.llvm

import com.google.common.collect.MapMaker
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrClassFieldAccessExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrGenericTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.independentEquals
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer.Companion.autoBoxOrUnbox
import io.github.tmarsteel.emerge.backend.llvm.codegen.findSimpleTypeBound
import io.github.tmarsteel.emerge.backend.llvm.codegen.llvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAttribute
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmStructType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.PhiBucket
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArraySliceType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.TypeinfoType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.buildArraySliceOfEntireArray
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.sliceBase
import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * Helps with automatic boxing and unboxing of values
 */
internal sealed interface Autoboxer {
    fun getBoxedType(context: EmergeLlvmContext): EmergeClassType

    /**
     * Overrides the [TypeinfoType.canonicalNamePtr] on the boxed type; e.g. for `emerge.platform.S8Box`,
     * overrides to `emerge.core.S8` so that the typeinfo of S8Box can act as the effective typeinfo for S8.
     */
    fun getTypeinfoNameOverrideInContext(context: EmergeLlvmContext): CanonicalElementName.BaseType?

    val unboxedType: LlvmType

    val omitConstructorAndDestructor: Boolean

    /**
     * to be invoked on the [Autoboxer] of the [IrClassFieldAccessExpression.base]s type. If this function
     * returns `true` the [readAccess] must be rewritten using [rewriteAccessIntoTheBox].
     */
    fun isAccessingIntoTheBox(context: EmergeLlvmContext, readAccess: IrClassFieldAccessExpression): Boolean

    /**
     * @see isAccessingIntoTheBox
     * Inserts instructions on the [BasicBlockBuilder] that perform the correct steps for accessing the boxed value
     * @return the unboxed value
     */
    context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
    fun rewriteAccessIntoTheBox(readAccess: IrClassFieldAccessExpression): LlvmValue<*>

    /**
     * Given a value of the type this autoboxer is responsible for should be stored in a reference of type [IrType].
     * @return whether storing the value there requires boxing it.
     */
    fun isBox(context: EmergeLlvmContext, type: IrType): Boolean

    /**
     * Given [llvmValue] is of some type `T` for which [isBox] = `false` inserts instructions on the [BasicBlockBuilder]
     * that create a box around [llvmValue]
     * @return the boxed value
     */
    context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
    fun box(llvmValue: LlvmValue<*>): LlvmValue<*>

    /**
     * Assumes [value] is a box according to [isBox] and that [value] does not hold a
     * null value at runtime, even if its type is nullable.
     */
    context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
    fun unbox(llvmValue: LlvmValue<*>): LlvmValue<*>

    fun getReferenceSiteType(context: EmergeLlvmContext, referenceSiteType: IrType, forceBoxed: Boolean): LlvmType {
        return if (forceBoxed || referenceSiteType.isNullable) pointerTo(getBoxedType(context)) else unboxedType
    }

    /**
     * the type that the programmer and the frontend handle is a primitive type (integer, boolean, float, ...)
     */
    class PrimitiveType(
        val boxedTypeGetter: (EmergeLlvmContext) -> EmergeClassType,
        /** the name of the emerge member variable in the boxed type that holds the raw value */
        val boxValueHoldingMemberVariableName: String,
        val primitiveTypeGetter: (EmergeLlvmContext) -> IrClass,
        override val unboxedType: LlvmType,
    ) : Autoboxer {
        override val omitConstructorAndDestructor = true

        override fun getBoxedType(context: EmergeLlvmContext): EmergeClassType {
            return boxedTypeGetter(context)
        }

        override fun getTypeinfoNameOverrideInContext(context: EmergeLlvmContext): CanonicalElementName.BaseType? {
            return primitiveTypeGetter(context).canonicalName
        }

        override fun isAccessingIntoTheBox(
            context: EmergeLlvmContext,
            readAccess: IrClassFieldAccessExpression
        ): Boolean = false

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun rewriteAccessIntoTheBox(readAccess: IrClassFieldAccessExpression): LlvmValue<*> {
            throw UnsupportedOperationException("cannot access into an unboxed type")
        }

        override fun isBox(context: EmergeLlvmContext, type: IrType): Boolean {
            if (type.isNullable || type is IrUnionType) {
                return true
            }

            val valueTypeBound = type.findSimpleTypeBound()
            if (valueTypeBound.baseType != primitiveTypeGetter(context)) {
                return true
            }

            return false
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun box(llvmValue: LlvmValue<*>): LlvmValue<*> {
            check(llvmValue.type == unboxedType) {
                "cannot box an ${llvmValue.type} as a $unboxedType"
            }
            with(builder) {
                val boxedType = getBoxedType(builder.context)
                val box = call(boxedType.constructor, listOf(llvmValue))
                return box
            }
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun unbox(llvmValue: LlvmValue<*>): LlvmValue<*> {
            with(builder) {
                val boxedType = getBoxedType(context)
                val valueHolderMember = boxedType.irClass.fields.single()
                val valueAsBoxPtr = llvmValue.reinterpretAs(pointerTo(boxedType))
                return getelementptr(valueAsBoxPtr)
                    .member(valueHolderMember)
                    .get()
                    .dereference()
            }
        }
    }

    /**
     * Used for bridging `emerge.core.reflection.ReflectionBaseType` to [TypeinfoType]
     */
    object ReflectionBaseType : Autoboxer {
        override val omitConstructorAndDestructor = true

        override fun getBoxedType(context: EmergeLlvmContext): EmergeClassType {
            return context.boxTypeReflectionBaseType
        }

        override fun getTypeinfoNameOverrideInContext(context: EmergeLlvmContext): CanonicalElementName.BaseType? {
            return context.rawReflectionBaseTypeClazz.canonicalName
        }

        override val unboxedType: LlvmType get() = pointerTo(TypeinfoType.GENERIC)

        private val memberVariableMappings: Map<String, TypeinfoType.() -> LlvmStructType.Member<TypeinfoType, *>> =
            mapOf(
                "supertypes" to { supertypes },
                "supertypeTemplates" to { supertypeTemplates },
                "canonicalName" to { canonicalNamePtr },
                "isConst" to { isConst },
                "isNonToken" to { isNonToken },
                "isClass" to { isClass },
            )

        override fun isAccessingIntoTheBox(
            context: EmergeLlvmContext,
            readAccess: IrClassFieldAccessExpression
        ): Boolean {
            check(readAccess.base.type.autoboxer === this)
            return readAccess.memberVariable?.name in memberVariableMappings
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun rewriteAccessIntoTheBox(readAccess: IrClassFieldAccessExpression): LlvmValue<*> {
            val baseValue = readAccess.base.declaration.llvmValue
            check(baseValue.type is LlvmPointerType<*> && baseValue.type.pointed is TypeinfoType) {
                "cannot rewrite this access, base value needs to be a pointer to typeinfo"
            }
            @Suppress("UNCHECKED_CAST")
            baseValue as LlvmValue<LlvmPointerType<TypeinfoType>>

            with(builder) {
                val memberName = readAccess.memberVariable!!.name
                val memberValue = getelementptr(baseValue)
                    .member {
                        memberVariableMappings.getValue(memberName).invoke(this) as LlvmStructType.Member<TypeinfoType, LlvmType>
                    }
                    .get()
                    .dereference()

                if (memberName == "supertypes" || memberName == "supertypeTemplates") {
                    // typeinfos point to the array object, emerge code sees the array as a slice
                    @Suppress("UNCHECKED_CAST")
                    return buildArraySliceOfEntireArray(memberValue as LlvmValue<LlvmPointerType<*>>)
                }

                return memberValue
            }
        }

        override fun isBox(context: EmergeLlvmContext, type: IrType): Boolean {
            if (type.isNullable || type is IrUnionType) {
                return true
            }

            val valueTypeBound = type.findSimpleTypeBound()
            if (valueTypeBound.baseType != context.rawReflectionBaseTypeClazz) {
                return true
            }

            return false
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun box(llvmValue: LlvmValue<*>, ): LlvmValue<*> {
            check(llvmValue.type is LlvmPointerType<*> && llvmValue.type.pointed is TypeinfoType) {
                "Autoboxer::box called on a value of unsupported type"
            }
            with(builder) {
                llvmValue as LlvmValue<LlvmPointerType<TypeinfoType>>
                val boxedType = getBoxedType(context)
                val boxed = PhiBucket(pointerTo(boxedType))
                conditionalBranch(
                    condition = isNull(llvmValue),
                    ifTrue = {
                        boxed.setBranchResult(context.nullValue(boxed.type))
                        concludeBranch()
                    },
                    ifFalse = {
                        boxed.setBranchResult(call(boxedType.constructor, listOf(llvmValue)))
                        concludeBranch()
                    }
                )
                val box = boxed.buildPhi()

                return box
            }
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun unbox(llvmValue: LlvmValue<*>): LlvmValue<*> {
            with(builder) {
                val boxedType = getBoxedType(context)
                val valueHolderMember = boxedType.irClass.memberVariables.single { it.name == "value" }
                    .readStrategy
                    .let { it as IrClass.MemberVariable.AccessStrategy.BareField }
                    .let { accessStrat -> boxedType.irClass.fields.single { it.id == accessStrat.fieldId } }

                val valueAsBoxPtr = llvmValue.reinterpretAs(pointerTo(boxedType))
                return getelementptr(valueAsBoxPtr)
                    .member(valueHolderMember)
                    .get()
                    .dereference()
            }
        }
    }

    /**
     * `emerge.core.Array`: is an [EmergeArraySliceType] wherever the reference is typed as an array, and
     * is boxed into `emerge.platform.ArrayBox` when referenced as one of its supertypes. A nullable array is a
     * slice with a null base; it boxes to and unboxes from a null pointer. Hence, other than for the other
     * [Autoboxer]s, [unbox] accepts null.
     * The box holds its own reference to the base of the slice.
     */
    object ArraySlice : Autoboxer {
        override val omitConstructorAndDestructor = true

        override fun getBoxedType(context: EmergeLlvmContext): EmergeClassType {
            return context.boxTypeArray
        }

        override fun getTypeinfoNameOverrideInContext(context: EmergeLlvmContext): CanonicalElementName.BaseType? {
            return null
        }

        override val unboxedType: LlvmType = EmergeArraySliceType

        override fun isAccessingIntoTheBox(context: EmergeLlvmContext, readAccess: IrClassFieldAccessExpression): Boolean = false

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun rewriteAccessIntoTheBox(readAccess: IrClassFieldAccessExpression): LlvmValue<*> {
            throw UnsupportedOperationException("cannot access into an array box")
        }

        override fun isBox(context: EmergeLlvmContext, type: IrType): Boolean {
            return type.boundBaseTypeOrNull()?.autoboxer !== this
        }

        override fun getReferenceSiteType(context: EmergeLlvmContext, referenceSiteType: IrType, forceBoxed: Boolean): LlvmType {
            return if (forceBoxed) pointerTo(getBoxedType(context)) else unboxedType
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun box(llvmValue: LlvmValue<*>): LlvmValue<*> {
            check(llvmValue.type == EmergeArraySliceType) {
                "cannot box an ${llvmValue.type} as an array"
            }
            @Suppress("UNCHECKED_CAST")
            llvmValue as LlvmValue<EmergeArraySliceType>
            with(builder) {
                val boxedType = getBoxedType(context)
                val boxed = PhiBucket(pointerTo(boxedType))
                conditionalBranch(
                    condition = isNull(llvmValue.sliceBase),
                    ifTrue = {
                        boxed.setBranchResult(context.nullValue(boxed.type))
                        concludeBranch()
                    },
                    ifFalse = {
                        boxed.setBranchResult(call(boxedType.constructor, listOf(llvmValue)))
                        concludeBranch()
                    }
                )
                return boxed.buildPhi()
            }
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun unbox(llvmValue: LlvmValue<*>): LlvmValue<*> {
            check(llvmValue.type is LlvmPointerType<*>)
            @Suppress("UNCHECKED_CAST")
            llvmValue as LlvmValue<LlvmPointerType<*>>
            with(builder) {
                val unboxed = PhiBucket(EmergeArraySliceType)
                conditionalBranch(
                    condition = isNull(llvmValue),
                    ifTrue = {
                        unboxed.setBranchResult(context.nullValue(EmergeArraySliceType))
                        concludeBranch()
                    },
                    ifFalse = {
                        unboxed.setBranchResult(unboxNotNull(llvmValue))
                        concludeBranch()
                    }
                )
                return unboxed.buildPhi()
            }
        }

        /** like [unbox], for a [box] that is known not to be null */
        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        fun unboxNotNull(box: LlvmValue<*>): LlvmValue<EmergeArraySliceType> {
            with(builder) {
                val boxedType = getBoxedType(context)
                @Suppress("UNCHECKED_CAST")
                return getelementptr(box.reinterpretAs(pointerTo(boxedType)))
                    .member(boxedType.irClass.fields.single())
                    .get()
                    .dereference() as LlvmValue<EmergeArraySliceType>
            }
        }
    }

    /**
     * used for types that resemble pointers in the C FFI. In contrast to the primitive emerge types,
     * the user/input program is handling the **boxed** version of the value, but under the hood it
     * should be simplified to a primitive version wherever possible, without the input program being able
     * to even mention that primitive type.
     */
    class CFfiPointerType(
        val boxedTypeGetter: (EmergeLlvmContext) -> EmergeClassType,
        val memberVariableNameToAccessUnboxedValue: String,
        override val unboxedType: LlvmType,
    ) : Autoboxer {
        override val omitConstructorAndDestructor = false

        override fun getReferenceSiteType(context: EmergeLlvmContext, referenceSiteType: IrType, forceBoxed: Boolean): LlvmType {
            // A null C pointer is a null LLVM pointer, not a null reference to a boxed pointer object.
            return if (forceBoxed) pointerTo(getBoxedType(context)) else unboxedType
        }

        override fun getBoxedType(context: EmergeLlvmContext): EmergeClassType {
            return boxedTypeGetter(context)
        }

        override fun getTypeinfoNameOverrideInContext(context: EmergeLlvmContext): CanonicalElementName.BaseType? {
            return null
        }

        override fun isAccessingIntoTheBox(
            context: EmergeLlvmContext,
            readAccess: IrClassFieldAccessExpression,
        ): Boolean {
            check(readAccess.base.type.autoboxer === this)
            return readAccess.memberVariable?.name == memberVariableNameToAccessUnboxedValue
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun rewriteAccessIntoTheBox(readAccess: IrClassFieldAccessExpression): LlvmValue<*> {
            // currently this has to work for CPointer<T> only

            val resultAutoboxer = readAccess.evaluatesTo.autoboxer
            if (resultAutoboxer == null) {
                // reference type
                return readAccess.base.declaration.llvmValue.reinterpretAs(unboxedType)
            } else {
                with(builder) {
                    // value type, dereference
                    return readAccess.base.declaration.llvmValue
                        .reinterpretAs(pointerTo(resultAutoboxer.unboxedType))
                        .dereference()
                }
            }
        }

        val constructorByContext = MapMaker().weakKeys().makeMap<EmergeLlvmContext, LlvmFunction<LlvmPointerType<EmergeClassType>>>()
        fun getConstructorIntrinsic(context: EmergeLlvmContext, name: CanonicalElementName.Function): LlvmFunction<LlvmPointerType<EmergeClassType>> {
            return constructorByContext.computeIfAbsent(context) { _ ->
                val emergeClazz = getBoxedType(context)
                val valueField = emergeClazz.irClass.singleMemberVariableField
                val template = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<EmergeClassType>>(
                    name.toString(),
                    pointerTo(emergeClazz),
                ) {
                    val unboxedValue by param(unboxedType)

                    body {
                        val heapAllocation = emergeClazz.allocateUninitializedDynamicObject(this)
                        store(unboxedValue, getelementptr(heapAllocation).member(valueField).get())
                        ret(heapAllocation)
                    }
                }
                context.registerIntrinsic(template)
            }
        }

        fun getDestructorIntrinsic(context: EmergeLlvmContext): LlvmFunction<LlvmVoidType> {
            return context.registerIntrinsic(boxDestructor)
        }

        override fun isBox(context: EmergeLlvmContext, type: IrType): Boolean {
            if (type is IrSimpleType && type.baseType == getBoxedType(context).irClass) {
                // nullability is not relevant here; a null reference in emerge is a perfectly fine null pointer in C
                return false
            }

            return true
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun box(llvmValue: LlvmValue<*>): LlvmValue<*> {
            with(builder) {
                check(llvmValue.type == unboxedType)
                @Suppress("UNCHECKED_CAST")
                val pointer = llvmValue as LlvmValue<LlvmPointerType<*>>
                val boxedType = getBoxedType(context)
                val boxed = PhiBucket(pointerTo(boxedType))
                conditionalBranch(
                    condition = isNull(pointer),
                    ifTrue = {
                        boxed.setBranchResult(context.nullValue(boxed.type))
                        concludeBranch()
                    },
                    ifFalse = {
                        boxed.setBranchResult(call(boxedType.constructor, listOf(pointer)))
                        concludeBranch()
                    },
                )
                return boxed.buildPhi()
            }
        }

        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        override fun unbox(llvmValue: LlvmValue<*>): LlvmValue<*> {
            throw UnsupportedOperationException("Cannot unbox a C FFI pointer")
        }
    }

    /** what [convert] did to get to [value] */
    sealed class Conversion(val value: LlvmValue<*>) {
        /** the [value] is the original one */
        class NotNeeded(value: LlvmValue<*>) : Conversion(value)
        /** the [value] is a new box with a reference count of 1, or null if a null array was boxed */
        class Boxed(value: LlvmValue<*>) : Conversion(value)
        /** the [value] was taken from a box. The reference counts are unchanged, including that of an array in the box. */
        class Unboxed(value: LlvmValue<*>) : Conversion(value)
    }

    companion object {
        fun requireNotAutoboxed(value: IrTemporaryValueReference, operation: String) {
            requireNotAutoboxed(value.type, operation)
            requireNotAutoboxed(value.declaration.type, operation)
        }

        fun requireNotAutoboxed(type: IrType, operation: String) {
            require(type.autoboxer == null) {
                "Boxed types are not supported for $operation; encountered $type"
            }
        }

        /**
         * Performs necessary auto boxing or unboxing on [value] before the value is to be used
         * with the semantics of [targetType]. E.g.
         * * if [value] is of type `S8` and [targetType] is `Any`, emits creation of a box.
         * * if [value] is of type `S8?` and [targetType] is `S8`, emits code that takes the value from inside the box
         */
        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        fun autoBoxOrUnbox(value: IrTemporaryValueReference, targetType: IrType): LlvmValue<*> {
            // the LLVM value is in the representation of the declared type, which may differ from value.type
            return autoBoxOrUnbox(value.declaration.llvmValue, value.declaration.type, targetType)
        }

        /**
         * @see autoBoxOrUnbox
         */
        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        fun autoBoxOrUnbox(llvmValue: LlvmValue<*>, irTypeOfValue: IrType, targetIrType: IrType): LlvmValue<*> {
            return convert(llvmValue, irTypeOfValue, targetIrType).value
        }

        /**
         * Like [autoBoxOrUnbox], for code that has to take care of the references to the boxes.
         */
        context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
        fun convert(llvmValue: LlvmValue<*>, irTypeOfValue: IrType, targetIrType: IrType): Conversion {
            if (irTypeOfValue.independentEquals(targetIrType)) {
                // ir types identical -> no autoboxing needed
                return Conversion.NotNeeded(llvmValue)
            }

            val valueAutoboxer = irTypeOfValue.autoboxer
            val targetAutoboxer = targetIrType.autoboxer
            if (valueAutoboxer == null && targetAutoboxer == null) {
                // neither source type nor target type have autoboxing semantics -> no autoboxing needed
                return Conversion.NotNeeded(llvmValue)
            }

            if (valueAutoboxer == null) {
                // the source type doesn't have autoboxing semantics
                check(targetAutoboxer != null) { "assured by previous check" }
                check(targetAutoboxer.isBox(builder.context, irTypeOfValue))
                return when {
                    targetAutoboxer.isBox(builder.context, targetIrType) -> Conversion.NotNeeded(llvmValue)
                    llvmValue.type == targetAutoboxer.unboxedType -> Conversion.NotNeeded(llvmValue)
                    else -> Conversion.Unboxed(targetAutoboxer.unbox(llvmValue))
                }
            }

            if (targetAutoboxer == null) {
                return when {
                    valueAutoboxer.isBox(builder.context, irTypeOfValue) -> Conversion.NotNeeded(llvmValue)
                    else -> Conversion.Boxed(valueAutoboxer.box(llvmValue))
                }
            }

            check(valueAutoboxer === targetAutoboxer) {
                "autoboxing cannot convert between types - value is $irTypeOfValue, target is $targetIrType (${builder.currentDebugLocation()})"
            }

            val valueIsBox = valueAutoboxer.isBox(builder.context, irTypeOfValue)
            val targetIsBox = targetAutoboxer.isBox(builder.context, targetIrType)

            return when {
                valueIsBox == targetIsBox -> Conversion.NotNeeded(llvmValue)
                valueIsBox -> Conversion.Unboxed(valueAutoboxer.unbox(llvmValue))
                else -> {
                    check(!valueIsBox && targetIsBox)
                    Conversion.Boxed(targetAutoboxer.box(llvmValue))
                }
            }
        }
    }
}

internal fun IrType.boundBaseTypeOrNull(): IrBaseType? = when (this) {
    is IrSimpleType -> baseType
    is IrParameterizedType -> simpleType.baseType
    is IrGenericTypeReference -> effectiveBound.boundBaseTypeOrNull()
    is IrIntersectionType -> representativeComponent?.boundBaseTypeOrNull()
    is IrUnionType -> null
}

private val boxDestructor = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.destructBox",
    LlvmVoidType,
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)

    val self by param(LlvmPointerType.pointerTo(LlvmVoidType))

    body {
        call(context.freeFunction, listOf(self))
        retVoid()
    }
}