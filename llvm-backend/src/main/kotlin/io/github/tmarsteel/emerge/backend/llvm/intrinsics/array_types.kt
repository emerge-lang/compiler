package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.backend.GET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.SET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeVariance
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.codegen.anyValueBase
import io.github.tmarsteel.emerge.backend.llvm.codegen.sizeof
import io.github.tmarsteel.emerge.backend.llvm.dsl.*
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep.Companion.index
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.fallibleSuccess
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.retFallibleVoid
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.instructionAliasAttributes
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmTypeRef
import io.github.tmarsteel.emerge.backend.llvm.jna.NativeI32FlagGroup
import io.github.tmarsteel.emerge.backend.llvm.singleMemberVariableField

internal object EmergeArrayBaseType : LlvmNamedStructType("anyarray"), EmergeHeapAllocated {
    val anyBase by structMember(EmergeHeapAllocatedValueBaseType)
    val elementCount by structMember(EmergeUWordType)
    /** the `emerge.core.reflection.Type` of the elements; a counted reference */
    val elementType by structMember(PointerToAnyEmergeValue)

    override fun pointerToCommonBase(
        builder: BasicBlockBuilder<*, *>,
        value: LlvmValue<*>
    ): GetElementPointerStep<EmergeHeapAllocatedValueBaseType> {
        require(value.type is LlvmPointerType<*>)
        with(builder) {
            return getelementptr(value.reinterpretAs(pointerTo(this@EmergeArrayBaseType))).member { anyBase }
        }
    }

    override fun assureReinterpretableAsAnyValue(context: LlvmContext, selfInContext: LlvmTypeRef) {
        check(Llvm.LLVMOffsetOfElement(context.targetData.ref, selfInContext, anyBase.indexInStruct) == 0L)
    }

    override fun computeDiType(diBuilder: DiBuilder): LlvmDebugInfo.Type {
        return computeDiType(this, diBuilder, listOf(::anyBase, ::elementCount, ::elementType), NativeI32FlagGroup())
    }
}

/**
 * The reference-site representation of every `emerge.core.Array<...>`: a view of [length] elements of the
 * array object [base], starting at element [offset].
 */
internal object EmergeArraySliceType : LlvmNamedStructType("arrayslice") {
    val base by structMember(pointerTo(EmergeArrayBaseType))
    val offset by structMember(EmergeUWordType)
    val length by structMember(EmergeUWordType)
}

context(builder: BasicBlockBuilder<*, *>)
internal val LlvmValue<EmergeArraySliceType>.sliceBase: LlvmValue<LlvmPointerType<EmergeArrayBaseType>>
    get() = builder.extractValue(this) { base }

context(builder: BasicBlockBuilder<*, *>)
internal val LlvmValue<EmergeArraySliceType>.sliceOffset: LlvmValue<EmergeUWordType>
    get() = builder.extractValue(this) { offset }

context(builder: BasicBlockBuilder<*, *>)
internal val LlvmValue<EmergeArraySliceType>.sliceLength: LlvmValue<EmergeUWordType>
    get() = builder.extractValue(this) { length }

context(builder: BasicBlockBuilder<*, *>)
internal fun buildArraySlice(
    base: LlvmValue<LlvmPointerType<*>>,
    offset: LlvmValue<EmergeUWordType>,
    length: LlvmValue<EmergeUWordType>,
): LlvmValue<EmergeArraySliceType> {
    with(builder) {
        var slice: LlvmValue<EmergeArraySliceType> = context.undefValue(EmergeArraySliceType)
        slice = insertValue(slice, base.reinterpretAs(pointerTo(EmergeArrayBaseType))) { this.base }
        slice = insertValue(slice, offset) { this.offset }
        slice = insertValue(slice, length) { this.length }
        return slice
    }
}

/** @return a slice covering the entire array object [base] */
context(builder: BasicBlockBuilder<*, *>)
internal fun buildArraySliceOfEntireArray(base: LlvmValue<LlvmPointerType<*>>): LlvmValue<EmergeArraySliceType> {
    with(builder) {
        val typedBase = base.reinterpretAs(pointerTo(EmergeArrayBaseType))
        val elementCount = getelementptr(typedBase)
            .member { elementCount }
            .get()
            .dereference()
        return buildArraySlice(typedBase, context.uWord(0u), elementCount)
    }
}

/**
 * @return a pointer to the element at [index] in the slice [slice], assuming its base is of type [arrayType].
 * Doesn't check bounds.
 */
context(builder: BasicBlockBuilder<*, *>)
internal fun <Element : LlvmType> sliceElementPointer(
    arrayType: EmergeArrayType<Element>,
    slice: LlvmValue<EmergeArraySliceType>,
    index: LlvmValue<EmergeUWordType>,
): LlvmValue<LlvmPointerType<Element>> {
    with(builder) {
        return getelementptr(slice.sliceBase.reinterpretAs(pointerTo(arrayType)))
            .member { elements }
            .index(add(slice.sliceOffset, index))
            .get()
    }
}

/**
 * Builds a constant slice covering all of [baseArray], a constant array object.
 */
internal fun EmergeLlvmContext.buildConstantSliceOf(
    baseArray: LlvmValue<LlvmPointerType<*>>,
    elementCount: Long,
): LlvmConstant<EmergeArraySliceType> {
    return EmergeArraySliceType.buildConstantIn(this) {
        setValue(EmergeArraySliceType.base, baseArray.reinterpretAs(pointerTo(EmergeArrayBaseType)))
        setValue(EmergeArraySliceType.offset, uWord(0u))
        setValue(EmergeArraySliceType.length, uWord(elementCount.toULong()))
    }
}

internal class EmergeArrayType<Element : LlvmType>(
    elementTypeName: String,

    val elementType: Element,

    /**
     * A function of the signature (self: Array<Element>, index: UWord) -> Any, to be placed in the vtable.
     * This is important for arrays of primitives, as this function will do the automatic boxing (e.g. S8 -> S8Box)
     */
    private val virtualGetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmPointerType<out EmergeHeapAllocated>>>,

    /**
     * A function of the signature nothrow (self: Array<Element>, index: UWord) -> Any, to be placed in the vtable.
     * This is important for arrays of primitives, as this function will do the automatic boxing (e.g. S8 -> S8Box)
     */
    private val virtualGetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>>,

    /**
     * A function of the signature (self: Array<Element>, index: UWord, value: Any) -> Unit, to be placed in the vtable.
     * This is important for arrays of primitives, as this function will do the automatic unboxing (e.g. S8Box -> S8)
     */
    private val virtualSetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid>,

    /**
     * A function of the signature nothrow (self: Array<Element>, index: UWord, value: Any) -> Unit, to be placed in the vtable.
     * This is important for arrays of primitives, as this function will do the automatic unboxing (e.g. S8Box -> S8)
     */
    private val virtualSetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,

    /**
     * like [virtualGetterWithFallibleBoundsCheck], but doesn't do any boxing; assumes the caller knows the binary types.
     */
    val rawGetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<Element>>,

    /**
     * like [virtualGetterWithFallibleBoundsCheck], but doesn't do any boxing; assumes the caller knows the binary types.
     */
    val rawGetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, Element>,

    /**
     * like [rawGetterWithFallibleBoundsCheck], but doesn't check the bounds; hence also nothrow.
     */
    val rawGetterWithoutBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, Element>,

    /**
     * like [virtualSetterWithFallibleBoundsCheck], but doesn't do any unboxing; assumes the caller knows the binary types.
     */
    val rawSetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid>,

    /**
     * like [virtualSetterWithFallibleBoundsCheck], but doesn't do any unboxing; assumes the caller knows the binary types.
     */
    val rawSetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,

    /**
     * like [rawSetterWithFallibleBoundsCheck], but doesn't check the bounds, hence also nothrow
     */
    val rawSetterWithoutBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,

    /**
     * implementation for `emerge.core.reflection.type`
     */
    private val runtimeTypeGetter: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>>,

    /**
     * the finalizer for this array type
     */
    private val finalizer: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,

    /**
     * A function of the signature (size: UWord, defaultValue: Element, elementType: Type) -> Array<Element> that
     * creates a new array of the given size and sets all the elements to the given value.
     */
    val defaultValueConstructor: KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType>,

    /**
     * Like [defaultValueConstructor], but takes the default value in its boxed form (`Any`), so that all array types
     * share one signature: (size: UWord, defaultValue: Any, elementType: Type) -> Array<Element>. Used when the
     * array type is chosen at runtime, see `arrayNewDynamic`.
     */
    val defaultValueConstructorFromBoxed: KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType>,

    /**
     * A function of the signature <T>() -> Array<T> that creates a new and empty array of the given type
     */
    val emptyValueConstructor: KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType>,
) : LlvmNamedStructType("array_$elementTypeName"), EmergeHeapAllocated {
    val base by structMember(EmergeArrayBaseType)
    val elements by structMember(LlvmArrayType(0L, elementType))

    /**
     * A function of the signature nothrow (self: Array<Element>) -> COpaquePointer, to be placed in the vtable.
     * Returns the address of the first element of the slice.
     */
    private val virtualAddressOfFirst: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<LlvmVoidType>> by lazy {
        KotlinLlvmFunction.define(
            "emerge.platform.array_${elementTypeName}_addressOfFirst",
            pointerTo(LlvmVoidType),
        ) {
            val self by param(EmergeArraySliceType)
            body {
                ret(sliceElementPointer(this@EmergeArrayType, self, context.uWord(0u)).reinterpretAs(pointerTo(LlvmVoidType)))
            }
        }
    }

    /**
     * Array objects are never visible to emerge code as values of type `Any`; [EmergeArraySliceType]s are boxed
     * into `emerge.platform.ArrayBox` for that. Hence, this typeinfo only serves for the vtable and the finalizer.
     */
    val typeinfo = StaticAndDynamicTypeInfo.defineRaw(
        { _ -> name },
        emptyList(),
        { ctx -> ctx.registerIntrinsic(finalizer) },
        { ctx -> ctx.registerIntrinsic(runtimeTypeGetter) },
        { mapOf(
            VIRTUAL_FUNCTION_HASH_GET_ELEMENT_FALLIBLE to registerIntrinsic(virtualGetterWithFallibleBoundsCheck),
            VIRTUAL_FUNCTION_HASH_GET_ELEMENT_PANIC    to registerIntrinsic(virtualGetterWithPanicBoundsCheck),
            VIRTUAL_FUNCTION_HASH_SET_ELEMENT_FALLIBLE to registerIntrinsic(virtualSetterWithFallibleBoundsCheck),
            VIRTUAL_FUNCTION_HASH_SET_ELEMENT_PANIC    to registerIntrinsic(virtualSetterWithPanicBoundsCheck),
            VIRTUAL_FUNCTION_HASH_ADDRESS_OF_FIRST     to registerIntrinsic(virtualAddressOfFirst),
        ) },
    )

    /**
     * A constructor that will allocate an array of [this] type, filled with [LlvmContext.undefValue]s. Signature:
     *
     *     declare ptr array_E__ctor(%word elementCount, ptr elementType)
     *
     * where `elementType` is the `emerge.core.reflection.Type` of the elements, stored in the header (a reference
     * the array holds from then on).
     */
    val constructorOfNullEntries: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<EmergeArrayType<Element>>> by lazy {
        KotlinLlvmFunction.define(
            super.name + "__ctor",
            pointerTo(this),
        ) {
            val elementCount by param(EmergeUWordType)
            val reifiedElementType by param(PointerToReifiedType)
            body {
                val allocationSizeForContiguousElements = callIntrinsic(multiplyArraySizeOrPanic, listOf(elementType.sizeof(), elementCount))
                val allocationSize = callIntrinsic(addArraySizeOrPanic, listOf(this@EmergeArrayType.sizeof(), allocationSizeForContiguousElements))
                val allocation = heapAllocate(allocationSize)
                    .reinterpretAs(pointerTo(this@EmergeArrayType))

                // initialize the any
                val anyBasePtr = getelementptr(allocation)
                    .member { base }
                    .member { anyBase }
                    .get()
                store(context.uWord(1u), getelementptr(anyBasePtr).member { strongReferenceCount }.get())
                store(typeinfo.provide(context).dynamic, getelementptr(anyBasePtr).member { typeinfo }.get())
                store(context.nullValue(pointerTo(EmergeWeakReferenceCollectionType)), getelementptr(anyBasePtr).member { weakReferenceCollection }.get())

                // initialize the array
                val arrayElementCountPtr = getelementptr(allocation)
                    .member { base }
                    .member { this@member.elementCount }
                    .get()
                store(elementCount, arrayElementCountPtr)
                store(
                    reifiedElementType,
                    getelementptr(allocation)
                        .member { base }
                        .member { this@member.elementType }
                        .get()
                )
                reifiedElementType.afterReferenceCreated(isNullable = false)

                // set all the data to 0
                memset(
                    getelementptr(allocation)
                        .member { elements }
                        .index(context.uWord(0u))
                        .get(),
                    context.s8(0),
                    allocationSizeForContiguousElements,
                )

                ret(allocation)
            }
        }
    }

    override fun computeRaw(context: LlvmContext): LlvmTypeRef {
        val raw = super.computeRaw(context)
        assureReinterpretableAsAnyValue(context, raw)
        return raw
    }

    override fun computeDiType(diBuilder: DiBuilder): LlvmDebugInfo.Type {
        return computeDiType(this, diBuilder, listOf(::base, ::elements), NativeI32FlagGroup())
    }

    override fun assureReinterpretableAsAnyValue(context: LlvmContext, selfInContext: LlvmTypeRef) {
        check(Llvm.LLVMOffsetOfElement(context.targetData.ref, selfInContext, base.indexInStruct) == 0L)
    }

    override fun pointerToCommonBase(
        builder: BasicBlockBuilder<*, *>,
        value: LlvmValue<*>
    ): GetElementPointerStep<EmergeHeapAllocatedValueBaseType> {
        check(value.type is LlvmPointerType<*>)
        with(builder) {
            return getelementptr(value.reinterpretAs(pointerTo(this@EmergeArrayType)))
                .member { base }
                .member { anyBase }
        }
    }

    /**
     * @param elementType the static `emerge.core.reflection.Type` of the elements
     */
    fun <Raw> buildConstantIn(
        context: EmergeLlvmContext,
        data: Collection<Raw>,
        reifiedElementType: LlvmConstant<LlvmPointerType<out EmergeHeapAllocated>>,
        rawTransform: (Raw) -> LlvmValue<Element>,
    ): LlvmConstant<LlvmInlineStructType> {
        /*
        there is a problem with constant arrays of the dynamic-array format of emerge:
        array types are declared with [0 x %element] so no space is wasted but getelementptr access
        is well defined. However, declaring a constant "Hello World" string directly against an
        array type is not valid:

        @myString = global %array_i8 { %anyarray { %anyvalue { ... }, i64 11 }, [11 x i8] c"Hello World" }

        LLVM will complain that we put an [13 x i8] where a [0 x i8] should go.
        The solution: declare the global as what it is, but use %array_i8 when referring to it:

        @myString = global { %anyarray, [11 x i8] } { %anyarray { %anyvalue { ... }, i64 11 }, [11 x i8] c"Hello World" }

        and when referring to it:

        define i8 @access_string_constant(i64 %index) {
        entry:
            %elementPointer = getelementptr %array_i8, ptr @myString, i32 0, i32 1, i64 %index
            %value = load i8, ptr %elementPointer
            ret i8 %value
        }

        Hence: here, we don't use ArrayType.buildConstantIn, but hand-roll it to do the typing trick
         */

        val anyArrayBaseConstant = EmergeArrayBaseType.buildConstantIn(context) {
            setValue(EmergeArrayBaseType.anyBase, EmergeHeapAllocatedValueBaseType.buildConstantIn(context) {
                setValue(EmergeHeapAllocatedValueBaseType.strongReferenceCount, context.uWord(1u))
                setValue(EmergeHeapAllocatedValueBaseType.typeinfo, typeinfo.provide(context).static)
                setValue(
                    EmergeHeapAllocatedValueBaseType.weakReferenceCollection,
                    context.nullValue(pointerTo(EmergeWeakReferenceCollectionType))
                )
            })
            setValue(EmergeArrayBaseType.elementCount, context.uWord(data.size.toULong()))
            setValue(EmergeArrayBaseType.elementType, reifiedElementType)
        }
        val payload = LlvmArrayType(data.size.toLong(), elementType).buildConstantIn(
            context,
            data.map { rawTransform(it) },
        )

        val inlineConstant = LlvmInlineStructType.buildInlineTypedConstantIn(
            context,
            anyArrayBaseConstant,
            payload
        )

        val anyArrayBaseOffsetInGeneralType = Llvm.LLVMOffsetOfElement(
            context.targetData.ref,
            this.getRawInContext(context),
            base.indexInStruct,
        )
        val anyArrayBaseOffsetInConstant = Llvm.LLVMOffsetOfElement(
            context.targetData.ref,
            inlineConstant.type.getRawInContext(context),
            0,
        )
        check(anyArrayBaseOffsetInConstant == anyArrayBaseOffsetInGeneralType)

        val firstElementOffsetInGeneralType = Llvm.LLVMOffsetOfElement(
            context.targetData.ref,
            this.getRawInContext(context),
            1,
        )
        val firstElementOffsetInConstant = Llvm.LLVMOffsetOfElement(
            context.targetData.ref,
            inlineConstant.type.getRawInContext(context),
            1,
        )
        check(firstElementOffsetInConstant == firstElementOffsetInGeneralType)

        return inlineConstant
    }

    companion object {
        val VIRTUAL_FUNCTION_HASH_GET_ELEMENT_FALLIBLE: ULong = 0b0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000uL
        val VIRTUAL_FUNCTION_HASH_GET_ELEMENT_PANIC: ULong    = 0b0100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000uL
        val VIRTUAL_FUNCTION_HASH_SET_ELEMENT_FALLIBLE: ULong = 0b1000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000uL
        val VIRTUAL_FUNCTION_HASH_SET_ELEMENT_PANIC: ULong    = 0b1100_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000uL
        val VIRTUAL_FUNCTION_HASH_ADDRESS_OF_FIRST: ULong     = 0b0010_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000_0000uL
    }
}

internal val valueArrayDestructor = KotlinLlvmFunction.define<EmergeLlvmContext, _>("emerge.platform.destructValueArray", LlvmVoidType) {
    val self by param(PointerToAnyEmergeValue)
    body {
        // nothing to do for the array elements; there are no references, just values, so no dropping needed
        self.reinterpretAs(pointerTo(EmergeArrayBaseType)).dropElementType()
        call(context.freeFunction, listOf(self))
        retVoid()
    }
}

/** drops the reference to the element type held by the array header */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun LlvmValue<LlvmPointerType<EmergeArrayBaseType>>.dropElementType() {
    with(builder) {
        getelementptr(this@dropElementType)
            .member { elementType }
            .get()
            .dereference()
            .afterReferenceDropped(isNullable = false)
    }
}

private fun <Element : LlvmType> buildValueArrayBoxingElementGetterWithFallibleBoundsCheck(
    typeName: String,
    getValueArrayType: () -> EmergeArrayType<Element>,
    getBoxType: EmergeLlvmContext.() -> EmergeClassType,
): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmPointerType<out EmergeHeapAllocated>>> {
    return KotlinLlvmFunction.define(
        "emerge.platform.array_${typeName}_getBoxed_fallibleBoundsCheck",
        EmergeFallibleCallResult.ofEmergeReference,
    ) {
        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        body {
            inlineFallibleBoundsCheck(self, index)

            val raw = sliceElementPointer(getValueArrayType(), self, index).dereference()

            ret(fallibleSuccess(call(getBoxType(context).constructor, listOf(raw)).reinterpretAs(PointerToAnyEmergeValue)))
        }
    }
}

private fun <Element : LlvmType> buildValueArrayBoxingElementGetterWithPanicBoundsCheck(
    typeName: String,
    getValueArrayType: () -> EmergeArrayType<Element>,
    getBoxType: EmergeLlvmContext.() -> EmergeClassType,
): KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>> {
    return KotlinLlvmFunction.define(
        "emerge.platform.value_${typeName}_getBoxed_panicBoundsCheck",
        PointerToAnyEmergeValue,
    ) {
        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        body {
            inlinePanicBoundsCheck(self, index)

            val raw = sliceElementPointer(getValueArrayType(), self, index).dereference()
            val box = call(getBoxType(context).constructor, listOf(raw))
            ret(box.reinterpretAs(PointerToAnyEmergeValue))
        }
    }
}

private fun <Element : LlvmType> buildValueArrayBoxingElementSetterWithFallibleBoundsCheck(
    typeName: String,
    getValueArrayType: () -> EmergeArrayType<Element>,
    getBoxType: EmergeLlvmContext.() -> EmergeClassType,
): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid> {
    return KotlinLlvmFunction.define(
        "emerge.platform.array_${typeName}_setBoxed_fallibleBoundsCheck",
        EmergeFallibleCallResult.OfVoid,
    ) {
        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        val valueBoxAny by param(PointerToAnyEmergeValue)
        body {
            val arrayType = getValueArrayType()
            val boxType = getBoxType(context)
            val valueMember = boxType.irClass.fields.single()
            check(context.getReferenceSiteType(valueMember.type) == arrayType.elementType)

            val valueBox = valueBoxAny.reinterpretAs(pointerTo(boxType))

            inlineFallibleBoundsCheck(self, index)
            val raw = getelementptr(valueBox)
                .member(boxType.irClass.fields.single())
                .get()
                .dereference()
                .reinterpretAs(arrayType.elementType)

            store(raw, sliceElementPointer(arrayType, self, index))
            retFallibleVoid()
        }
    }
}

private fun <Element : LlvmType> buildValueArrayBoxingElementSetterWithPanicBoundsCheck(
    typeName: String,
    getValueArrayType: () -> EmergeArrayType<Element>,
    getBoxType: EmergeLlvmContext.() -> EmergeClassType,
): KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> {
    return KotlinLlvmFunction.define(
        "emerge.platform.array_${typeName}_setBoxed_panicBoundsCheck",
        LlvmVoidType,
    ) {
        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        val valueBoxAny by param(PointerToAnyEmergeValue)
        body {
            val arrayType = getValueArrayType()
            val boxType = getBoxType(context)
            val valueMember = boxType.irClass.fields.single()
            check(context.getReferenceSiteType(valueMember.type) == arrayType.elementType)

            val valueBox = valueBoxAny.reinterpretAs(pointerTo(boxType))

            inlinePanicBoundsCheck(self, index)
            val raw = getelementptr(valueBox)
                .member(boxType.irClass.fields.single())
                .get()
                .dereference()
                .reinterpretAs(arrayType.elementType)

            store(raw, sliceElementPointer(arrayType, self, index))
            retVoid()
        }
    }
}

private fun <Element : LlvmType> buildValueArrayRawGetterWithoutBoundsCheck(
    elementTypeName: String,
    elementType: Element,
    getSelfType: () -> EmergeArrayType<Element>
) : KotlinLlvmFunction<EmergeLlvmContext, Element> {
    return KotlinLlvmFunction.define<_, _>(
        "emerge.core.array_${elementTypeName}_rawGet_noBoundsCheck",
        elementType,
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)
        functionAttribute(LlvmFunctionAttribute.AlwaysInline)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)

        body {
            ret(sliceElementPointer(getSelfType(), self, index).dereference())
        }
    }
}

private fun <Element : LlvmType> buildRawGetterWithFallibleBoundsCheck(
    name: String,
    elementType: Element,
    rawGetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<Element>> {
    return KotlinLlvmFunction.define<_, _>(
        name,
        EmergeFallibleCallResult.WithValue(elementType),
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)

        body {
            inlineFallibleBoundsCheck(self, index)
            val raw = call(context.registerIntrinsic(rawGetterNoBoundsCheck), listOf(self, index))
            ret(fallibleSuccess(raw))
        }
    }
}

private fun <Element : LlvmType> buildRawGetterWithPanicBoundsCheck(
    name: String,
    elementType: Element,
    rawGetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, Element> {
    return KotlinLlvmFunction.define<_, _>(
        name,
        elementType,
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)

        body {
            inlinePanicBoundsCheck(self, index)
            val raw = call(context.registerIntrinsic(rawGetterNoBoundsCheck), listOf(self, index))
            ret(raw)
        }
    }
}

private fun <Element : LlvmType> buildValueArrayRawSetterWithoutBoundsCheck(
    elementTypeName: String,
    elementType: Element,
    getSelfType: () -> EmergeArrayType<Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> {
    return KotlinLlvmFunction.define<_, _>(
        "emerge.core.array_${elementTypeName}_rawSetNoBoundsCheck",
        LlvmVoidType,
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)
        functionAttribute(LlvmFunctionAttribute.AlwaysInline)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        val value by param(elementType)

        body {
            store(value, sliceElementPointer(getSelfType(), self, index))
            retVoid()
        }
    }
}

private fun <Element : LlvmType> buildRawSetterWithFallibleBoundsCheck(
    name: String,
    elementType: Element,
    rawSetterWithoutBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid> {
    return KotlinLlvmFunction.define<_, _>(
        name,
        EmergeFallibleCallResult.OfVoid,
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        val value by param(elementType)

        body {
            inlineFallibleBoundsCheck(self, index)
            call(context.registerIntrinsic(rawSetterWithoutBoundsCheck), listOf(self, index, value))
            retFallibleVoid()
        }
    }
}

private fun <Element : LlvmType> buildRawSetterWithPanicBoundsCheck(
    name: String,
    elementType: Element,
    rawSetterWithoutBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>,
) : KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> {
    return KotlinLlvmFunction.define<_, _>(
        name,
        LlvmVoidType,
    ) {
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.NoFree)

        val self by param(EmergeArraySliceType)
        val index by param(EmergeUWordType)
        val value by param(elementType)

        body {
            inlinePanicBoundsCheck(self, index)
            call(context.registerIntrinsic(rawSetterWithoutBoundsCheck), listOf(self, index, value))
            retVoid()
        }
    }
}

private fun <Element : LlvmType> buildValueArrayDefaultValueConstructor(
    elementTypeName: String,
    elementType: Element,
    getSelfType: () -> EmergeArrayType<Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType> {
    return KotlinLlvmFunction.define<_, _>(
        "emerge.core.array_${elementTypeName}_defaultValueCtor",
        EmergeArraySliceType,
    ) {
        val size by param(EmergeUWordType)
        val defaultValue by param(elementType)
        val reifiedElementType by param(PointerToReifiedType)

        body {
            val arrayPtr = call(context.registerIntrinsic(getSelfType().constructorOfNullEntries), listOf(size, reifiedElementType))
            val indexStack = alloca(EmergeUWordType)
            store(context.uWord(0u), indexStack)
            loop {
                val index = indexStack.dereference()

                conditionalBranch(
                    condition = icmp(index, LlvmIntPredicate.EQUAL, size),
                    ifTrue = { this@loop.breakLoop() }
                )

                store(
                    defaultValue,
                    getelementptr(arrayPtr)
                        .member { elements }
                        .index(index)
                        .get()
                )
                store(add(index, context.uWord(1u)), indexStack)
                loopContinue()
            }
            ret(buildArraySlice(arrayPtr, context.uWord(0u), size))
        }
    }
}

private fun <Element : LlvmType> buildEmptyArrayConstructor(
    fullFunctionName: String,
    getSelfType: () -> EmergeArrayType<Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType> {
    return KotlinLlvmFunction.define<_, _>(
        fullFunctionName,
        EmergeArraySliceType,
    ) {
        val reifiedElementType by param(PointerToReifiedType)

        body {
            val zero = context.uWord(0u)
            val arrayPtr = call(context.registerIntrinsic(getSelfType().constructorOfNullEntries), listOf(zero, reifiedElementType))
            ret(buildArraySlice(arrayPtr, zero, zero))
        }
    }
}

/**
 * @param getBoxType the box class for the element type; [EmergeArrayType.defaultValueConstructorFromBoxed] reads the
 * raw element out of its single member variable
 */
internal fun <Element : LlvmType> buildValueArrayType(
    elementTypeName: String,
    elementType: Element,
    getBoxType: EmergeLlvmContext.() -> EmergeClassType,
) : EmergeArrayType<Element> {
    lateinit var arrayTypeHolder: EmergeArrayType<Element>
    val virtualFallibleGetter = buildValueArrayBoxingElementGetterWithFallibleBoundsCheck(elementTypeName, { arrayTypeHolder }, getBoxType)
    val virtualPanicGetter = buildValueArrayBoxingElementGetterWithPanicBoundsCheck(elementTypeName, { arrayTypeHolder }, getBoxType)
    val virtualFallibleSetter = buildValueArrayBoxingElementSetterWithFallibleBoundsCheck(elementTypeName, { arrayTypeHolder }, getBoxType)
    val virtualPanicSetter = buildValueArrayBoxingElementSetterWithPanicBoundsCheck(elementTypeName, { arrayTypeHolder }, getBoxType)
    val rawGetterWithoutBoundsCheck = buildValueArrayRawGetterWithoutBoundsCheck(elementTypeName, elementType, { arrayTypeHolder })
    val rawGetterWithFallibleBoundsCheck = buildRawGetterWithFallibleBoundsCheck("emerge.core.array_${elementTypeName}_rawGetWithFallibleBoundsCheck", elementType, rawGetterWithoutBoundsCheck)
    val rawGetterWithPanicBoundsCheck = buildRawGetterWithPanicBoundsCheck("emerge.core.array_${elementTypeName}_rawGetWithPanicBoundsCheck", elementType, rawGetterWithoutBoundsCheck)
    val rawSetterWithoutBoundsCheck = buildValueArrayRawSetterWithoutBoundsCheck(elementTypeName, elementType, { arrayTypeHolder })
    val rawSetterWithFallibleBoundsCheck = buildRawSetterWithFallibleBoundsCheck("emerge.core.array_${elementTypeName}_rawSetWithFallibleBoundsCheck", elementType, rawSetterWithoutBoundsCheck)
    val rawSetterWithPanicBoundsCheck = buildRawSetterWithPanicBoundsCheck("emerge.core.array_${elementTypeName}_rawSetWithPanicBoundsCheck", elementType, rawSetterWithoutBoundsCheck)
    val defaultValueCtor = buildValueArrayDefaultValueConstructor(elementTypeName, elementType, { arrayTypeHolder })
    val defaultValueCtorFromBoxed = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
        "emerge.core.array_${elementTypeName}_defaultValueCtorFromBoxed",
        EmergeArraySliceType,
    ) {
        val size by param(EmergeUWordType)
        val boxedDefaultValue by param(PointerToAnyEmergeValue)
        val reifiedElementType by param(PointerToReifiedType)

        body {
            val boxType = getBoxType(context)
            val rawDefaultValue = getelementptr(boxedDefaultValue.reinterpretAs(pointerTo(boxType)))
                .member(boxType.irClass.singleMemberVariableField)
                .get()
                .dereference()
                .reinterpretAs(elementType)
            ret(call(context.registerIntrinsic(defaultValueCtor), listOf(size, rawDefaultValue, reifiedElementType)))
        }
    }
    val emptyCtor = buildEmptyArrayConstructor("emerge.core.array_${elementTypeName}_emptyCtor", { arrayTypeHolder })
    arrayTypeHolder = EmergeArrayType(
        elementTypeName,
        elementType,
        virtualFallibleGetter,
        virtualPanicGetter,
        virtualFallibleSetter,
        virtualPanicSetter,
        rawGetterWithFallibleBoundsCheck,
        rawGetterWithPanicBoundsCheck,
        rawGetterWithoutBoundsCheck,
        rawSetterWithFallibleBoundsCheck,
        rawSetterWithPanicBoundsCheck,
        rawSetterWithoutBoundsCheck,
        rawArrayObjectRuntimeTypeGetter,
        valueArrayDestructor,
        defaultValueCtor,
        defaultValueCtorFromBoxed,
        emptyCtor,
    )

    return arrayTypeHolder
}

/** intrinsic for emerge.std.Array::copy */
private fun <Element : LlvmIntegerType> buildValueArrayCopy(
    elementType: Element,
    getSelfType: () -> EmergeArrayType<Element>,
) : KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> {
    val typename = when (elementType) {
        is EmergeSWordType -> "sword"
        is EmergeUWordType -> "uword"
        is LlvmFixedIntegerType -> (if (elementType.isSigned) "s" else "u") + elementType.nBits.toString()
        else -> error("Should never happen")
    }
    return KotlinLlvmFunction.define<_, _>(
        "emerge.core.array_${typename}_copy",
        LlvmVoidType,
    ) {
        val source by param(EmergeArraySliceType)
        val sourceOffset by param(EmergeUWordType)
        val dest by param(EmergeArraySliceType)
        val destOffset by param(EmergeUWordType)
        val length by param(EmergeUWordType)

        body {
            conditionalBranch(
                condition = isZero(length),
                ifTrue = {
                    retVoid()
                }
            )

            val sourceMinSizeResult = call(UnsignedWordAddWithOverflow, listOf(sourceOffset, length))
            conditionalBranch(
                condition = or(
                    extractValue(sourceMinSizeResult) { hadOverflow },
                    icmp(extractValue(sourceMinSizeResult) { result }, LlvmIntPredicate.UNSIGNED_GREATER_THAN, source.sliceLength),
                ),
                ifTrue = {
                    inlinePanic("length overflows bounds of source")
                }
            )

            val destMinSizeResult = call(UnsignedWordAddWithOverflow, listOf(destOffset, length))
            conditionalBranch(
                condition = or(
                    extractValue(destMinSizeResult) { hadOverflow },
                    icmp(extractValue(destMinSizeResult) { result }, LlvmIntPredicate.UNSIGNED_GREATER_THAN, dest.sliceLength),
                ),
                ifTrue = {
                    inlinePanic("length overflows bounds of dest")
                }
            )

            // memmove semantics are needed because source and dest can be overlapping slices of the same array
            memmove(
                destination = sliceElementPointer(getSelfType(), dest, destOffset),
                source = sliceElementPointer(getSelfType(), source, sourceOffset),
                mul(elementType.sizeof(), length)
            )

            retVoid()
        }
    }
}

val EmergeBoolArrayCopyFn = buildValueArrayCopy(LlvmBooleanType) { EmergeBooleanArrayType }
val EmergeS8ArrayCopyFn = buildValueArrayCopy(LlvmS8Type) { EmergeS8ArrayType }
val EmergeU8ArrayCopyFn = buildValueArrayCopy(LlvmU8Type) { EmergeU8ArrayType }
val EmergeS16ArrayCopyFn = buildValueArrayCopy(LlvmS16Type) { EmergeS16ArrayType }
val EmergeU16ArrayCopyFn = buildValueArrayCopy(LlvmU16Type) { EmergeU16ArrayType }
val EmergeS32ArrayCopyFn = buildValueArrayCopy(LlvmS32Type) { EmergeS32ArrayType }
val EmergeU32ArrayCopyFn = buildValueArrayCopy(LlvmU32Type) { EmergeU32ArrayType }
val EmergeS64ArrayCopyFn = buildValueArrayCopy(LlvmS64Type) { EmergeS64ArrayType }
val EmergeU64ArrayCopyFn = buildValueArrayCopy(LlvmU64Type) { EmergeU64ArrayType }
val EmergeSWordArrayCopyFn = buildValueArrayCopy(EmergeSWordType) { EmergeSWordArrayType }
val EmergeUWordArrayCopyFn = buildValueArrayCopy(EmergeUWordType) { EmergeUWordArrayType }

private fun buildArraySizeArithmeticOrPanic(
    name: String,
    llvmIntrinsicName: String,
): KotlinLlvmFunction<EmergeLlvmContext, EmergeUWordType> {
    val llvmIntrinsic = LlvmIntrinsic(
        llvmIntrinsicName,
        listOf(EmergeUWordType),
        listOf(EmergeUWordType, EmergeUWordType),
        object : LlvmInlineStructType() {
            val result by structMember(EmergeUWordType)
            val hadOverflow by structMember(LlvmBooleanType)
        },
    )

    return KotlinLlvmFunction.define(name, EmergeUWordType) {
        val operand1 by param(EmergeUWordType)
        val operand2 by param(EmergeUWordType)
        body {
            val intrinsicResult = call(llvmIntrinsic, listOf(operand1, operand2))
            conditionalBranch(
                condition = extractValue(intrinsicResult) { hadOverflow },
                ifTrue = {
                    inlinePanic("out of memory: the size of the requested array exceeds the address space")
                },
            )
            ret(extractValue(intrinsicResult) { result })
        }
    }
}

private val multiplyArraySizeOrPanic = buildArraySizeArithmeticOrPanic("emerge.platform.array_multiplySizeOrPanic", "llvm.umul.with.overflow.*")
private val addArraySizeOrPanic = buildArraySizeArithmeticOrPanic("emerge.platform.array_addSizeOrPanic", "llvm.uadd.with.overflow.*")

internal val arrayRuntimeTypeGetter = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.Array::__runtime_type",
    PointerToAnyEmergeValue,
) {
    val self by param(PointerToAnyEmergeValue)

    body {
        val selfTypeInfo = self.anyValueBase().member { typeinfo }.get().dereference()
        val arrayObject = pointerToBoxedSliceBase(self).dereference().reinterpretAs(pointerTo(EmergeArrayBaseType))
        val elementType = getelementptr(arrayObject).member { elementType }.get().dereference()
        ret(newNamedType(selfTypeInfo, false, IrTypeMutability.READONLY, listOf(Pair(IrTypeVariance.INVARIANT, elementType))))
    }
}

private val rawArrayObjectRuntimeTypeGetter = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.rawArrayObject_getRuntimeType",
    PointerToAnyEmergeValue,
) {
    val self by param(PointerToAnyEmergeValue)
    body {
        inlinePanic("runtime type getter called on a raw array object")
    }
}

private val referenceArrayElementGetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>> = KotlinLlvmFunction.define(
    "emerge.platform.referenceArray_get_noBoundsCheck",
    PointerToAnyEmergeValue,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)

    instructionAliasAttributes()

    body {
        val referenceEntry = sliceElementPointer(EmergeReferenceArrayType, self, index).dereference()
        referenceEntry.afterReferenceCreated(isNullable = true)
        ret(referenceEntry)
    }
}

private val referenceArrayElementGetterFallibleBoundsCheck = buildRawGetterWithFallibleBoundsCheck(
    "emerge.platform.referenceArray_get_fallibleBoundsCheck",
    PointerToAnyEmergeValue,
    referenceArrayElementGetterNoBoundsCheck,
)

private val referenceArrayElementGetterPanicBoundsCheck = buildRawGetterWithPanicBoundsCheck(
    "emerge.platform.referenceArray_get_panicBoundsCheck",
    PointerToAnyEmergeValue,
    referenceArrayElementGetterNoBoundsCheck,
)

private val referenceArrayElementSetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.referenceArray_set_noBoundsCheck",
    LlvmVoidType,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    val value by param(PointerToAnyEmergeValue)
    body {
        val pointerToSlotInArray = sliceElementPointer(EmergeReferenceArrayType, self, index)
        val previousValue = pointerToSlotInArray.dereference()
        previousValue.afterReferenceDropped(isNullable = true)

        store(value, pointerToSlotInArray)
        value.afterReferenceCreated(isNullable = true)
        retVoid()
    }
}

private val referenceArrayElementSetterFallibleBoundsCheck = buildRawSetterWithFallibleBoundsCheck(
    "emerge.platform.referenceArray_set_fallibleBoundsCheck",
    PointerToAnyEmergeValue,
    referenceArrayElementSetterNoBoundsCheck,
)

private val referenceArrayElementSetterPanicBoundsCheck = buildRawSetterWithPanicBoundsCheck(
    "emerge.platform.referenceArray_set_panicBoundsCheck",
    PointerToAnyEmergeValue,
    referenceArrayElementSetterNoBoundsCheck,
)

private val referenceArrayFinalizer: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.referenceArray_finalize",
    LlvmVoidType,
) {
    val self by param(pointerTo(EmergeReferenceArrayType))
    body {
        val indexStackSlot = alloca(EmergeUWordType)
        store(context.uWord(0u), indexStackSlot)
        val size = getelementptr(self)
            .member { base }
            .member { elementCount }
            .get()
            .dereference()

        loop {
            val currentIndex = indexStackSlot.dereference()
            conditionalBranch(icmp(currentIndex, LlvmIntPredicate.EQUAL, size), ifTrue = {
                this@loop.breakLoop()
            })

            val element = getelementptr(self)
                .member { elements }
                .index(currentIndex)
                .get()
                .dereference()
            element.afterReferenceDropped(isNullable = true)

            val nextIndex = add(currentIndex, context.uWord(1u))
            store(nextIndex, indexStackSlot)
            loopContinue()
        }

        self.reinterpretAs(pointerTo(EmergeArrayBaseType)).dropElementType()
        call(context.freeFunction, listOf(self))
        retVoid()
    }
}

internal val EmergeReferenceArrayType: EmergeArrayType<LlvmPointerType<out EmergeHeapAllocated>> by lazy {
    lateinit var arrayTypeHolder: EmergeArrayType<LlvmPointerType<out EmergeHeapAllocated>>
    val defaultValueCtor = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
        "emerge.platform.ref_array_defaultValueCtor",
        EmergeArraySliceType,
    ) {
        val size by param(EmergeUWordType)
        val defaultValue by param(PointerToAnyEmergeValue)
        val reifiedElementType by param(PointerToReifiedType)

        body {
            // efficient refcounting
            conditionalBranch(
                condition = isNotNull(defaultValue),
                ifTrue = {
                    val refcountLocation = defaultValue
                        .anyValueBase()
                        .member { strongReferenceCount }
                        .get()
                    store(add(refcountLocation.dereference(), size), refcountLocation)
                    concludeBranch()
                }
            )
            val arrayPtr = call(context.registerIntrinsic(arrayTypeHolder.constructorOfNullEntries), listOf(size, reifiedElementType))
            val indexStack = alloca(EmergeUWordType, forceEntryBlock = true)
            store(context.uWord(0u), indexStack)
            loop {
                val index = indexStack.dereference()
                conditionalBranch(
                    condition = icmp(index, LlvmIntPredicate.EQUAL, size),
                    ifTrue = { this@loop.breakLoop() },
                )

                store(
                    defaultValue,
                    getelementptr(arrayPtr)
                        .member { elements }
                        .index(index)
                        .get()
                )
                store(add(index, context.uWord(1u)), indexStack)
                loopContinue()
            }

            ret(buildArraySlice(arrayPtr, context.uWord(0u), size))
        }
    }
    val emptyValueCtor = buildEmptyArrayConstructor("emerge.core.referenceArray_emptyCtor", { arrayTypeHolder })
    arrayTypeHolder = EmergeArrayType(
        "ref",
        elementType = PointerToAnyEmergeValue,
        virtualGetterWithFallibleBoundsCheck = referenceArrayElementGetterFallibleBoundsCheck,
        virtualGetterWithPanicBoundsCheck = referenceArrayElementGetterPanicBoundsCheck,
        virtualSetterWithFallibleBoundsCheck = referenceArrayElementSetterFallibleBoundsCheck,
        virtualSetterWithPanicBoundsCheck = referenceArrayElementSetterPanicBoundsCheck,
        rawGetterWithFallibleBoundsCheck = referenceArrayElementGetterFallibleBoundsCheck,
        rawGetterWithPanicBoundsCheck = referenceArrayElementGetterPanicBoundsCheck,
        rawGetterWithoutBoundsCheck = referenceArrayElementGetterNoBoundsCheck,
        rawSetterWithFallibleBoundsCheck = referenceArrayElementSetterFallibleBoundsCheck,
        rawSetterWithPanicBoundsCheck = referenceArrayElementSetterPanicBoundsCheck,
        rawSetterWithoutBoundsCheck = referenceArrayElementSetterNoBoundsCheck,
        runtimeTypeGetter = rawArrayObjectRuntimeTypeGetter,
        finalizer = referenceArrayFinalizer,
        defaultValueConstructor = defaultValueCtor,
        // the elements are the boxes
        defaultValueConstructorFromBoxed = defaultValueCtor,
        emptyValueConstructor = emptyValueCtor,
    )
    arrayTypeHolder
}

context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun LlvmValue<EmergeArraySliceType>.afterSliceReferenceCreated() {
    sliceBase.afterReferenceCreated(isNullable = true)
}

context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun LlvmValue<EmergeArraySliceType>.afterSliceReferenceDropped() {
    sliceBase.afterReferenceDropped(isNullable = true)
}

private val sliceArrayElementGetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeArraySliceType> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_get_noBoundsCheck",
    EmergeArraySliceType,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)

    body {
        val element = sliceElementPointer(EmergeSliceArrayType, self, index).dereference()
        element.afterSliceReferenceCreated()
        ret(element)
    }
}

private val sliceArrayElementSetterNoBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_set_noBoundsCheck",
    LlvmVoidType,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    val value by param(EmergeArraySliceType)
    body {
        val pointerToSlotInArray = sliceElementPointer(EmergeSliceArrayType, self, index)
        // the slot may still be zero-initialized, hence the nullable base
        pointerToSlotInArray.dereference().afterSliceReferenceDropped()

        store(value, pointerToSlotInArray)
        value.afterSliceReferenceCreated()
        retVoid()
    }
}

private val sliceArrayBoxingElementGetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmPointerType<out EmergeHeapAllocated>>> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_getBoxed_fallibleBoundsCheck",
    EmergeFallibleCallResult.ofEmergeReference,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    body {
        inlineFallibleBoundsCheck(self, index)
        val element = sliceElementPointer(EmergeSliceArrayType, self, index).dereference()
        ret(fallibleSuccess(Autoboxer.ArraySlice.box(element).reinterpretAs(PointerToAnyEmergeValue)))
    }
}

private val sliceArrayBoxingElementGetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_getBoxed_panicBoundsCheck",
    PointerToAnyEmergeValue,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    body {
        inlinePanicBoundsCheck(self, index)
        val element = sliceElementPointer(EmergeSliceArrayType, self, index).dereference()
        ret(Autoboxer.ArraySlice.box(element).reinterpretAs(PointerToAnyEmergeValue))
    }
}

private val sliceArrayBoxingElementSetterWithFallibleBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_setBoxed_fallibleBoundsCheck",
    EmergeFallibleCallResult.OfVoid,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    val valueBox by param(PointerToAnyEmergeValue)
    body {
        inlineFallibleBoundsCheck(self, index)
        call(context.registerIntrinsic(sliceArrayElementSetterNoBoundsCheck), listOf(self, index, Autoboxer.ArraySlice.unbox(valueBox)))
        retFallibleVoid()
    }
}

private val sliceArrayBoxingElementSetterWithPanicBoundsCheck: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_setBoxed_panicBoundsCheck",
    LlvmVoidType,
) {
    val self by param(EmergeArraySliceType)
    val index by param(EmergeUWordType)
    val valueBox by param(PointerToAnyEmergeValue)
    body {
        inlinePanicBoundsCheck(self, index)
        call(context.registerIntrinsic(sliceArrayElementSetterNoBoundsCheck), listOf(self, index, Autoboxer.ArraySlice.unbox(valueBox)))
        retVoid()
    }
}

private val sliceArrayFinalizer: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_finalize",
    LlvmVoidType,
) {
    val self by param(pointerTo(EmergeSliceArrayType))
    body {
        val indexStackSlot = alloca(EmergeUWordType)
        store(context.uWord(0u), indexStackSlot)
        val size = getelementptr(self)
            .member { base }
            .member { elementCount }
            .get()
            .dereference()

        loop {
            val currentIndex = indexStackSlot.dereference()
            conditionalBranch(icmp(currentIndex, LlvmIntPredicate.EQUAL, size), ifTrue = {
                this@loop.breakLoop()
            })

            getelementptr(self)
                .member { elements }
                .index(currentIndex)
                .get()
                .dereference()
                .afterSliceReferenceDropped()

            store(add(currentIndex, context.uWord(1u)), indexStackSlot)
            loopContinue()
        }

        self.reinterpretAs(pointerTo(EmergeArrayBaseType)).dropElementType()
        call(context.freeFunction, listOf(self))
        retVoid()
    }
}

/**
 * The array objects for arrays whose elements are arrays themselves: the elements are [EmergeArraySliceType]s.
 */
internal val EmergeSliceArrayType: EmergeArrayType<EmergeArraySliceType> by lazy {
    lateinit var arrayTypeHolder: EmergeArrayType<EmergeArraySliceType>
    val defaultValueCtor = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
        "emerge.platform.slice_array_defaultValueCtor",
        EmergeArraySliceType,
    ) {
        val size by param(EmergeUWordType)
        val defaultValue by param(EmergeArraySliceType)
        val reifiedElementType by param(PointerToReifiedType)

        body {
            val arrayPtr = call(context.registerIntrinsic(arrayTypeHolder.constructorOfNullEntries), listOf(size, reifiedElementType))
            val indexStack = alloca(EmergeUWordType, forceEntryBlock = true)
            store(context.uWord(0u), indexStack)
            loop {
                val index = indexStack.dereference()
                conditionalBranch(
                    condition = icmp(index, LlvmIntPredicate.EQUAL, size),
                    ifTrue = { this@loop.breakLoop() },
                )

                store(
                    defaultValue,
                    getelementptr(arrayPtr)
                        .member { elements }
                        .index(index)
                        .get()
                )
                defaultValue.afterSliceReferenceCreated()
                store(add(index, context.uWord(1u)), indexStack)
                loopContinue()
            }

            ret(buildArraySlice(arrayPtr, context.uWord(0u), size))
        }
    }
    val defaultValueCtorFromBoxed = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
        "emerge.platform.slice_array_defaultValueCtorFromBoxed",
        EmergeArraySliceType,
    ) {
        val size by param(EmergeUWordType)
        val boxedDefaultValue by param(PointerToAnyEmergeValue)
        val reifiedElementType by param(PointerToReifiedType)

        body {
            ret(call(
                context.registerIntrinsic(defaultValueCtor),
                listOf(size, Autoboxer.ArraySlice.unbox(boxedDefaultValue), reifiedElementType),
            ))
        }
    }
    val getterFallible = buildRawGetterWithFallibleBoundsCheck(
        "emerge.platform.sliceArray_get_fallibleBoundsCheck",
        EmergeArraySliceType,
        sliceArrayElementGetterNoBoundsCheck,
    )
    val getterPanic = buildRawGetterWithPanicBoundsCheck(
        "emerge.platform.sliceArray_get_panicBoundsCheck",
        EmergeArraySliceType,
        sliceArrayElementGetterNoBoundsCheck,
    )
    val setterFallible = buildRawSetterWithFallibleBoundsCheck(
        "emerge.platform.sliceArray_set_fallibleBoundsCheck",
        EmergeArraySliceType,
        sliceArrayElementSetterNoBoundsCheck,
    )
    val setterPanic = buildRawSetterWithPanicBoundsCheck(
        "emerge.platform.sliceArray_set_panicBoundsCheck",
        EmergeArraySliceType,
        sliceArrayElementSetterNoBoundsCheck,
    )
    arrayTypeHolder = EmergeArrayType(
        "slice",
        elementType = EmergeArraySliceType,
        virtualGetterWithFallibleBoundsCheck = sliceArrayBoxingElementGetterWithFallibleBoundsCheck,
        virtualGetterWithPanicBoundsCheck = sliceArrayBoxingElementGetterWithPanicBoundsCheck,
        virtualSetterWithFallibleBoundsCheck = sliceArrayBoxingElementSetterWithFallibleBoundsCheck,
        virtualSetterWithPanicBoundsCheck = sliceArrayBoxingElementSetterWithPanicBoundsCheck,
        rawGetterWithFallibleBoundsCheck = getterFallible,
        rawGetterWithPanicBoundsCheck = getterPanic,
        rawGetterWithoutBoundsCheck = sliceArrayElementGetterNoBoundsCheck,
        rawSetterWithFallibleBoundsCheck = setterFallible,
        rawSetterWithPanicBoundsCheck = setterPanic,
        rawSetterWithoutBoundsCheck = sliceArrayElementSetterNoBoundsCheck,
        runtimeTypeGetter = rawArrayObjectRuntimeTypeGetter,
        finalizer = sliceArrayFinalizer,
        defaultValueConstructor = defaultValueCtor,
        defaultValueConstructorFromBoxed = defaultValueCtorFromBoxed,
        emptyValueConstructor = buildEmptyArrayConstructor("emerge.core.referenceArray_emptyCtor", { arrayTypeHolder }),
    )
    arrayTypeHolder
}

private val referenceArrayTrimmedCopyFn: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.referenceArray_trimmedCopy",
    LlvmVoidType,
) {
    val source by param(EmergeArraySliceType)
    val sourceOffset by param(EmergeUWordType)
    val dest by param(EmergeArraySliceType)
    val destOffset by param(EmergeUWordType)
    val length by param(EmergeUWordType)

    body {
        conditionalBranch(
            condition = isZero(length),
            ifTrue = {
                retVoid()
            },
        )

        val indexStackSlot = alloca(EmergeUWordType)
        store(context.uWord(0u), indexStackSlot)
        loop {
            val index = indexStackSlot.dereference()
            conditionalBranch(
                condition = icmp(index, LlvmIntPredicate.EQUAL, length),
                ifTrue = { this@loop.breakLoop() },
            )

            val element = call(
                context.registerIntrinsic(referenceArrayElementGetterNoBoundsCheck),
                listOf(source, add(sourceOffset, index)),
            )
            call(
                context.registerIntrinsic(referenceArrayElementSetterNoBoundsCheck),
                listOf(dest, add(destOffset, index), element),
            )
            element.afterReferenceDropped(isNullable = true)

            store(add(index, context.uWord(1u)), indexStackSlot)
            loopContinue()
        }
        retVoid()
    }
}

private val sliceArrayTrimmedCopyFn: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.sliceArray_trimmedCopy",
    LlvmVoidType,
) {
    val source by param(EmergeArraySliceType)
    val sourceOffset by param(EmergeUWordType)
    val dest by param(EmergeArraySliceType)
    val destOffset by param(EmergeUWordType)
    val length by param(EmergeUWordType)

    body {
        conditionalBranch(
            condition = isZero(length),
            ifTrue = {
                retVoid()
            },
        )

        val indexStackSlot = alloca(EmergeUWordType)
        store(context.uWord(0u), indexStackSlot)
        loop {
            val index = indexStackSlot.dereference()
            conditionalBranch(
                condition = icmp(index, LlvmIntPredicate.EQUAL, length),
                ifTrue = { this@loop.breakLoop() },
            )

            val element = call(
                context.registerIntrinsic(sliceArrayElementGetterNoBoundsCheck),
                listOf(source, add(sourceOffset, index)),
            )
            call(
                context.registerIntrinsic(sliceArrayElementSetterNoBoundsCheck),
                listOf(dest, add(destOffset, index), element),
            )
            element.afterSliceReferenceDropped()

            store(add(index, context.uWord(1u)), indexStackSlot)
            loopContinue()
        }
        retVoid()
    }
}

private val typeInfoArrayTrimmedCopyFn: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    "emerge.platform.typeInfoArray_trimmedCopy",
    LlvmVoidType,
) {
    val source by param(EmergeArraySliceType)
    val sourceOffset by param(EmergeUWordType)
    val dest by param(EmergeArraySliceType)
    val destOffset by param(EmergeUWordType)
    val length by param(EmergeUWordType)

    body {
        conditionalBranch(
            condition = isZero(length),
            ifTrue = {
                retVoid()
            },
        )

        val arrayType = PointerToEmergeArrayOfPointersToTypeInfoType.pointed
        val indexStackSlot = alloca(EmergeUWordType)
        store(context.uWord(0u), indexStackSlot)
        loop {
            val index = indexStackSlot.dereference()
            conditionalBranch(
                condition = icmp(index, LlvmIntPredicate.EQUAL, length),
                ifTrue = { this@loop.breakLoop() },
            )

            val element = call(
                context.registerIntrinsic(arrayType.rawGetterWithoutBoundsCheck),
                listOf(source, add(sourceOffset, index)),
            )
            call(
                context.registerIntrinsic(arrayType.rawSetterWithoutBoundsCheck),
                listOf(dest, add(destOffset, index), element),
            )

            store(add(index, context.uWord(1u)), indexStackSlot)
            loopContinue()
        }
        retVoid()
    }
}

/**
 * implementation of `emerge.ffi.c.addressOfFirst`; works for slices of all element types by dispatching
 * on the base array object.
 */
internal val arrayAddressOfFirst = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.ffi.c.addressOfFirst",
    pointerTo(LlvmVoidType),
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)
    functionAttribute(LlvmFunctionAttribute.NoFree)

    val self by param(EmergeArraySliceType)

    body {
        val addressOfFirstFn = call(context.registerIntrinsic(getDynamicCallAddress), listOf(
            self.sliceBase,
            context.uWord(EmergeArrayType.VIRTUAL_FUNCTION_HASH_ADDRESS_OF_FIRST),
        ))
        ret(call(addressOfFirstFn, LlvmFunctionType(pointerTo(LlvmVoidType), listOf(EmergeArraySliceType)), listOf(self)))
    }
}

internal val arraySize = KotlinLlvmFunction.define<LlvmContext, _>(
    "emerge.core.Array::size",
    EmergeUWordType,
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)
    val self by param(EmergeArraySliceType)
    body {
        ret(self.sliceLength)
    }
}

context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun slicedIsOutOfBounds(
    self: LlvmValue<EmergeArraySliceType>,
    fromIndex: LlvmValue<EmergeUWordType>,
    toIndexExclusive: LlvmValue<EmergeUWordType>,
): LlvmValue<LlvmBooleanType> = with(builder) {
    or(
        icmp(fromIndex, LlvmIntPredicate.UNSIGNED_GREATER_THAN, toIndexExclusive),
        icmp(toIndexExclusive, LlvmIntPredicate.UNSIGNED_GREATER_THAN, self.sliceLength),
    )
}

context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun buildSubSlice(
    self: LlvmValue<EmergeArraySliceType>,
    fromIndex: LlvmValue<EmergeUWordType>,
    toIndexExclusive: LlvmValue<EmergeUWordType>,
): LlvmValue<EmergeArraySliceType> {
    with(builder) {
        val subSlice = buildArraySlice(
            self.sliceBase,
            add(self.sliceOffset, fromIndex),
            sub(toIndexExclusive, fromIndex),
        )
        // the result is a new reference to the base
        subSlice.afterSliceReferenceCreated()
        return subSlice
    }
}

/** implementation of `emerge.core.Array::slice` */
internal val arraySlice = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::slice",
    EmergeFallibleCallResult.WithValue(EmergeArraySliceType),
) {
    val self by param(EmergeArraySliceType)
    val fromIndex by param(EmergeUWordType)
    val toIndexExclusive by param(EmergeUWordType)

    body {
        conditionalBranch(
            condition = slicedIsOutOfBounds(self, fromIndex, toIndexExclusive),
            ifTrue = {
                val invalidIndex = select(
                    icmp(toIndexExclusive, LlvmIntPredicate.UNSIGNED_GREATER_THAN, self.sliceLength),
                    toIndexExclusive,
                    fromIndex,
                )
                inlineThrow(context.arrayIndexOutOfBoundsErrorType.irClass, listOf(invalidIndex))
            }
        )
        ret(fallibleSuccess(buildSubSlice(self, fromIndex, toIndexExclusive)))
    }
}

/** implementation of `emerge.core.Array::sliceOrPanic` */
internal val arraySliceOrPanic = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::sliceOrPanic",
    EmergeArraySliceType,
) {
    val self by param(EmergeArraySliceType)
    val fromIndex by param(EmergeUWordType)
    val toIndexExclusive by param(EmergeUWordType)

    body {
        conditionalBranch(
            condition = slicedIsOutOfBounds(self, fromIndex, toIndexExclusive),
            ifTrue = {
                inlinePanic("Array slice bounds are out of range")
            }
        )
        ret(buildSubSlice(self, fromIndex, toIndexExclusive))
    }
}

private val arrayTrimmedCopyFnType = LlvmFunctionType(
    LlvmVoidType,
    listOf(EmergeArraySliceType, EmergeUWordType, EmergeArraySliceType, EmergeUWordType, EmergeUWordType),
)

private fun arrayTrimmedCopyFnFor(layoutKind: ArrayElementLayoutKind): KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> =
    when (layoutKind) {
        ArrayElementLayoutKind.REFERENCE -> referenceArrayTrimmedCopyFn
        ArrayElementLayoutKind.S8 -> EmergeS8ArrayCopyFn
        ArrayElementLayoutKind.U8 -> EmergeU8ArrayCopyFn
        ArrayElementLayoutKind.S16 -> EmergeS16ArrayCopyFn
        ArrayElementLayoutKind.U16 -> EmergeU16ArrayCopyFn
        ArrayElementLayoutKind.S32 -> EmergeS32ArrayCopyFn
        ArrayElementLayoutKind.U32 -> EmergeU32ArrayCopyFn
        ArrayElementLayoutKind.S64 -> EmergeS64ArrayCopyFn
        ArrayElementLayoutKind.U64 -> EmergeU64ArrayCopyFn
        ArrayElementLayoutKind.SWORD -> EmergeSWordArrayCopyFn
        ArrayElementLayoutKind.UWORD -> EmergeUWordArrayCopyFn
        ArrayElementLayoutKind.BOOL -> EmergeBoolArrayCopyFn
        ArrayElementLayoutKind.SLICE -> sliceArrayTrimmedCopyFn
        ArrayElementLayoutKind.TYPEINFO_PTR -> typeInfoArrayTrimmedCopyFn
    }

/** implementation of `emerge.core.Array::trimmed` */
internal val arrayTrimmed = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeArraySliceType>(
    "emerge.core.Array::trimmed",
    EmergeArraySliceType,
) {
    val self by param(EmergeArraySliceType)

    body {
        val elementType = getelementptr(self.sliceBase)
            .member { elementType }
            .get()
            .dereference()
        val newBase = callIntrinsic(arrayNewNullDynamic, listOf(self.sliceLength, elementType))
        val result = buildArraySliceOfEntireArray(newBase)
        val kind = callIntrinsic(arrayElementLayoutKindOfReifiedType, listOf(elementType))
        val table = context.functionTableByLayoutKind("array_trimmed_copy_by_layout") { layoutKind ->
            context.registerIntrinsic(arrayTrimmedCopyFnFor(layoutKind))
        }
        val copyFn = getelementptr(table).index(kind).get().dereference()
        call(
            copyFn,
            arrayTrimmedCopyFnType,
            listOf(self, context.uWord(0u), result, context.uWord(0u), self.sliceLength),
        )
        ret(result)
    }
}

/**
 * this must never be invoked directly. Either one of these gets invoked directly or through the vtable
 * * [referenceArrayElementGetterFallibleBoundsCheck]
 * * [buildValueArrayBoxingElementGetterWithFallibleBoundsCheck]
 *
 * or the backend must emit specialized code for accessing the elements, just as in [buildValueArrayBoxingElementGetterWithFallibleBoundsCheck],
 * because that depends on the element size.
 */
internal val arrayAbstractFallibleGet = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::${GET_AT_INDEX_FN_NAME}",
    EmergeFallibleCallResult.ofEmergeReference,
) {
    param(EmergeArraySliceType)
    param(EmergeUWordType)
    body {
        inlinePanic("abstract array getter invoked")
    }
}

/** like [arrayAbstractFallibleGet], but with a different return type. */
internal val arrayAbstractPanicGet = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::getOrPanic",
    PointerToAnyEmergeValue,
) {
    param(EmergeArraySliceType)
    param(EmergeUWordType)
    body {
        inlinePanic("abstract array getter invoked")
    }
}

/**
 * this must never be invoked directly. Either one of these gets invoked directly or through the vtable
 * * [referenceArrayElementSetterFallibleBoundsCheck]
 * * [buildValueArrayBoxingElementSetterWithFallibleBoundsCheck]
 *
 * or the backend must emit specialized code for accessing the elements, just as in [buildValueArrayBoxingElementSetterWithFallibleBoundsCheck],
 * because that depends on the element size.
 */
internal val arrayAbstractFallibleSet = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::${SET_AT_INDEX_FN_NAME}",
    EmergeFallibleCallResult.OfVoid,
) {
    param(EmergeArraySliceType)
    param(EmergeUWordType)
    param(PointerToAnyEmergeValue)
    body {
        inlinePanic("abstract array setter invoked")
    }
}

/** like [arrayAbstractFallibleSet], but with a different return type. */
internal val arrayAbstractPanicSet = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.Array::setOrPanic",
    LlvmVoidType,
) {
    param(EmergeArraySliceType)
    param(EmergeUWordType)
    param(PointerToAnyEmergeValue)
    body {
        inlinePanic("abstract array setter invoked")
    }
}

internal fun BasicBlockBuilder<*, *>.indexIsOutOfBounds(slice: LlvmValue<EmergeArraySliceType>, index: LlvmValue<EmergeUWordType>): LlvmValue<LlvmBooleanType> {
    return icmp(index, LlvmIntPredicate.UNSIGNED_GREATER_THAN_OR_EQUAL, slice.sliceLength)
}

internal fun BasicBlockBuilder<EmergeLlvmContext, out EmergeFallibleCallResult<*>>.inlineFallibleBoundsCheck(
    slice: LlvmValue<EmergeArraySliceType>,
    index: LlvmValue<EmergeUWordType>,
) {
    conditionalBranch(
        condition = indexIsOutOfBounds(slice, index),
        ifTrue = {
            inlineThrow(context.arrayIndexOutOfBoundsErrorType.irClass, listOf(index))
        }
    )
}

internal fun BasicBlockBuilder<EmergeLlvmContext, *>.inlinePanicBoundsCheck(
    slice: LlvmValue<EmergeArraySliceType>,
    index: LlvmValue<EmergeUWordType>,
) {
    conditionalBranch(
        condition = indexIsOutOfBounds(slice, index),
        ifTrue = {
           inlinePanic("Array index is out of bounds")
        }
    )
}

internal val EmergeS8ArrayType = buildValueArrayType("s8", LlvmS8Type, EmergeLlvmContext::boxTypeS8)
internal val EmergeU8ArrayType = buildValueArrayType("u8", LlvmU8Type, EmergeLlvmContext::boxTypeU8)
internal val EmergeS16ArrayType = buildValueArrayType("s16", LlvmS16Type, EmergeLlvmContext::boxTypeS16)
internal val EmergeU16ArrayType = buildValueArrayType("u16", LlvmU16Type, EmergeLlvmContext::boxTypeU16)
internal val EmergeS32ArrayType = buildValueArrayType("s32", LlvmS32Type, EmergeLlvmContext::boxTypeS32)
internal val EmergeU32ArrayType = buildValueArrayType("u32", LlvmU32Type, EmergeLlvmContext::boxTypeU32)
internal val EmergeS64ArrayType = buildValueArrayType("s64", LlvmS64Type, EmergeLlvmContext::boxTypeS64)
internal val EmergeU64ArrayType = buildValueArrayType("u64", LlvmU64Type, EmergeLlvmContext::boxTypeU64)
internal val EmergeSWordArrayType = buildValueArrayType("sword", EmergeSWordType, EmergeLlvmContext::boxTypeSWord)
internal val EmergeUWordArrayType = buildValueArrayType("uword", EmergeUWordType, EmergeLlvmContext::boxTypeUWord)
internal val EmergeBooleanArrayType = buildValueArrayType("bool", LlvmBooleanType, EmergeLlvmContext::boxTypeBool)
