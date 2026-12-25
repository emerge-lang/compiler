package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.autoboxer
import io.github.tmarsteel.emerge.backend.llvm.codegen.anyValueBase
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep.Companion.index
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmArrayType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmBooleanType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmConstant
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAddressType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAttribute
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS8Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.buildConstantIn
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.instructionAliasAttributes
import io.github.tmarsteel.emerge.backend.llvm.isUnit
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode

internal val nullWeakReferences = KotlinLlvmFunction.define<EmergeLlvmContext, _>("emerge.platform.nullWeakReferences", LlvmVoidType) {
    val self by param(PointerToAnyEmergeValue)
    body {
        val weakRefCollPtrPtr = self
            .anyValueBase()
            .member { weakReferenceCollection }
            .get()
        val weakRefCollPtr = weakRefCollPtrPtr.dereference()
        store(context.nullValue(pointerTo(EmergeWeakReferenceCollectionType)), weakRefCollPtrPtr)
        conditionalBranch(
            condition = isNotNull(weakRefCollPtr),
            ifTrue = {
                callIntrinsic(nullAndFreeWeakReferenceCollection, listOf(weakRefCollPtr))
                concludeBranch()
            }
        )
        retVoid()
    }
}

private val nullAndFreeWeakReferenceCollection: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> by lazy {
    KotlinLlvmFunction.define("emerge.platform.nullAndFreeWeakReferenceCollection", LlvmVoidType) {
        val collectionPtr by param(pointerTo(EmergeWeakReferenceCollectionType))
        body {
            val currentColIndexPtr = alloca(EmergeUWordType)
            store(context.uWord(0u), currentColIndexPtr)
            val nextCollPtr = getelementptr(collectionPtr)
                .member { next }
                .get()
                .dereference()
            conditionalBranch(
                condition = isNotNull(nextCollPtr),
                ifTrue = {
                    callIntrinsic(nullAndFreeWeakReferenceCollection, listOf(nextCollPtr))
                    concludeBranch()
                }
            )
            loop {
                val currentColIndex = currentColIndexPtr.dereference()

                conditionalBranch(
                    condition = icmp(currentColIndex, LlvmIntPredicate.EQUAL, context.uWord(EmergeWeakReferenceCollectionType.pointersToWeakReferences.type.elementCount.toULong())),
                    ifTrue = {
                        this@loop.breakLoop()
                    }
                )

                val referringReferencePtrPtr = getelementptr(collectionPtr)
                    .member { pointersToWeakReferences }
                    .index(currentColIndex)
                    .get()
                val referringReferencePtr = referringReferencePtrPtr.dereference()
                conditionalBranch(condition = isNotNull(referringReferencePtr), ifTrue = {
                    store(context.nullValue(PointerToAnyEmergeValue), referringReferencePtr)
                    store(context.nullValue(pointerTo(PointerToAnyEmergeValue)), referringReferencePtrPtr)
                    concludeBranch()
                })
                store(add(currentColIndex, context.uWord(1u)), currentColIndexPtr)
                loopContinue()
            }
            call(context.freeFunction, listOf(collectionPtr))
            retVoid()
        }
    }
}

/**
 * @param pointerToWeakReference points to the word-sized location in memory where the address of [objectBeingReferred]
 * is stored
 * @param objectBeingReferred a pointer to the object to which a weak reference exists
 */
internal val registerWeakReference = KotlinLlvmFunction.define<EmergeLlvmContext, _>("emerge.platform.registerWeakReference", LlvmVoidType) {
    val pointerToWeakReference by param(pointerTo(PointerToAnyEmergeValue))
    val objectBeingReferred by param(PointerToAnyEmergeValue)
    body registerWeakRefFn@{
        val currentWeakRefCollPtrPtrPtr = alloca(pointerTo(pointerTo(EmergeWeakReferenceCollectionType)))
        val currentCollIndexPtr = alloca(EmergeUWordType)
        store(
            objectBeingReferred
                .anyValueBase()
                .member { weakReferenceCollection }
                .get(),
            to = currentWeakRefCollPtrPtrPtr,
        )
        loop iterateCollections@{
            conditionalBranch(
                condition = isNull(currentWeakRefCollPtrPtrPtr.dereference().dereference()),
                ifTrue = {
                    this@iterateCollections.breakLoop()
                }
            )

            store(context.uWord(0u), to = currentCollIndexPtr)
            loop iterateCollectionEntries@{
                val currentColIndexValue = currentCollIndexPtr.dereference()
                conditionalBranch(
                    condition = icmp(currentColIndexValue, LlvmIntPredicate.EQUAL, context.uWord(EmergeWeakReferenceCollectionType.pointersToWeakReferences.type.elementCount.toULong())),
                    ifTrue = {
                        this@iterateCollectionEntries.breakLoop()
                    }
                )

                val entryPtr = getelementptr(currentWeakRefCollPtrPtrPtr.dereference().dereference())
                    .member { pointersToWeakReferences }
                    .index(currentColIndexValue)
                    .get()
                val entryValue = entryPtr.dereference()
                conditionalBranch(
                    condition = isNull(entryValue),
                    ifTrue = {
                        store(pointerToWeakReference, to = entryPtr)
                        retVoid()
                    }
                )
                store(
                    add(currentColIndexValue, context.uWord(1u)),
                    to = currentCollIndexPtr
                )
                loopContinue()
            }
            // the current collection doesn't have any free slots, try the next
            val nextCollPtrPtr = getelementptr(currentWeakRefCollPtrPtrPtr.dereference().dereference())
                .member { next }
                .get()
            store(nextCollPtrPtr, to = currentWeakRefCollPtrPtrPtr)
            loopContinue()
        }

        // all collections are filled, allocate a new one
        val newCollPtr = heapAllocate(EmergeWeakReferenceCollectionType)
        store(
            pointerToWeakReference,
            to = getelementptr(newCollPtr)
                .member { pointersToWeakReferences }
                .index(context.uWord(0u))
                .get()
        )
        store(newCollPtr, to = currentWeakRefCollPtrPtrPtr.dereference())
        retVoid()
    }
}

internal val unregisterWeakReference = KotlinLlvmFunction.define<EmergeLlvmContext, _>("emerge.platform.unregisterWeakReference", LlvmVoidType) {
    val pointerToWeakReference by param(pointerTo(PointerToAnyEmergeValue))
    val objectBeingReferred by param(PointerToAnyEmergeValue)
    body {
        conditionalBranch(condition = isNull(objectBeingReferred), ifTrue = {
            // the weak reference is already gone -> nothing to do
            retVoid()
        })
        val currentWeakRefCollPtrPtrPtr = alloca(pointerTo(pointerTo(EmergeWeakReferenceCollectionType)))
        store(
            objectBeingReferred
                .anyValueBase()
                .member { weakReferenceCollection }
                .get(),
            to = currentWeakRefCollPtrPtrPtr,
        )
        loop iterateCollections@{
            val currentWeakRefColl = currentWeakRefCollPtrPtrPtr.dereference().dereference()
            conditionalBranch(isNull(currentWeakRefColl), ifTrue = {
                this@iterateCollections.breakLoop()
            })

            val currentCollIndexPtr = alloca(EmergeUWordType, forceEntryBlock = true)
            store(context.uWord(0u), to = currentCollIndexPtr)
            loop iterateCollectionEntries@{
                val currentColIndexValue = currentCollIndexPtr.dereference()

                conditionalBranch(
                    condition = icmp(
                        currentColIndexValue,
                        LlvmIntPredicate.EQUAL,
                        context.uWord(EmergeWeakReferenceCollectionType.pointersToWeakReferences.type.elementCount.toULong())
                    ),
                    ifTrue = {
                        this@iterateCollectionEntries.breakLoop()
                    }
                )

                val entryPtr = getelementptr(currentWeakRefCollPtrPtrPtr.dereference().dereference())
                    .member { pointersToWeakReferences }
                    .index(currentColIndexValue)
                    .get()
                val entryValue = entryPtr.dereference()
                conditionalBranch(
                    condition = isEq(entryValue, pointerToWeakReference),
                    ifTrue = {
                        store(context.nullValue(pointerTo(PointerToAnyEmergeValue)), to = entryPtr)
                        retVoid()
                    }
                )
                store(
                    add(currentColIndexValue, context.uWord(1u)),
                    to = currentCollIndexPtr
                )
                loopContinue()
            }

            // the current collection doesn't have any free slots, try the next
            val nextCollPtrPtr = getelementptr(currentWeakRefColl)
                .member { next }
                .get()
            store(nextCollPtrPtr, to = currentWeakRefCollPtrPtrPtr)
            loopContinue()
        }
        inlinePanic("weak reference is not registered, cannot unregister")
    }
}

// TODO: mark with alwaysinline
private val afterReferenceCreatedNonNullable = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.afterReferenceCreatedNonNullable",
    LlvmVoidType,
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.AlwaysInline)
    functionAttribute(LlvmFunctionAttribute.NoFree)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)

    val inputRef by param(PointerToAnyEmergeValue)

    body {
        val referenceCountPtr = inputRef
            .anyValueBase()
            .member { strongReferenceCount }
            .get()

        store(
            add(referenceCountPtr.dereference(), context.uWord(1u)),
            referenceCountPtr,
        )
        retVoid()
    }
}

private val afterReferenceCreatedNullable = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.afterReferenceCreatedNullable",
    LlvmVoidType,
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.AlwaysInline)
    functionAttribute(LlvmFunctionAttribute.NoFree)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)

    val inputRef by param(PointerToAnyEmergeValue)

    body {
        conditionalBranch(isNotNull(inputRef), ifTrue = {
            callIntrinsic(afterReferenceCreatedNonNullable, listOf(inputRef))
            concludeBranch()
        })
        retVoid()
    }
}

/**
 * @param isNullable whether, according to the type information given by the frontend ([IrType.isNullable]),
 * the reference is nullable. If true, a runtime null-check will be emitted.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
internal fun LlvmValue<LlvmPointerType<out EmergeHeapAllocated>>.afterReferenceCreated(
    isNullable: Boolean,
) {
    if (isNullable) {
        callIntrinsic(afterReferenceCreatedNullable, listOf(this))
    } else {
        callIntrinsic(afterReferenceCreatedNonNullable, listOf(this))
    }
}

/**
 * @return whether this value of type [emergeType] is a reference to a reference-counted object. Whether a primitive
 * is one depends on how it is represented: a `S32` is not, a `S32?` is a reference to a box.
 */
private fun LlvmValue<LlvmType>.isReferenceTo(emergeType: IrType): Boolean {
    if (emergeType.isUnit || type == LlvmVoidType) {
        return false
    }

    return when (emergeType.autoboxer) {
        null,
        is Autoboxer.ArraySlice -> true
        is Autoboxer.PrimitiveType -> type is LlvmPointerType<*>
        is Autoboxer.ReflectionBaseType,
        is Autoboxer.CFfiPointerType -> false
    }
}

/**
 * A no-op iff this value is not a reference to an object, e.g. a primitive that is not boxed.
 *
 * Otherwise, increments the reference counter, potentially guarded by a null-check if [IrType.isNullable]
 * is `true`.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
internal fun LlvmValue<LlvmType>.afterReferenceCreated(
    emergeType: IrType,
) {
    if (emergeType.autoboxer === Autoboxer.ArraySlice && type == EmergeArraySliceType) {
        @Suppress("UNCHECKED_CAST")
        (this as LlvmValue<EmergeArraySliceType>).sliceBase.afterReferenceCreated(isNullable = true)
        return
    }
    if (!isReferenceTo(emergeType)) {
        return
    }

    val asAnyRef = reinterpretAs(PointerToAnyEmergeValue)
    asAnyRef.afterReferenceCreated(emergeType.isNullable)
}

private val dropReferenceFunction = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.dropReference",
    LlvmVoidType
) {
    functionAttribute(LlvmFunctionAttribute.Hot)

    val objectPtr by param(PointerToAnyEmergeValue)

    body {
        val referenceCountPtr = objectPtr.anyValueBase().member { strongReferenceCount }.get()
        val decremented = sub(referenceCountPtr.dereference(), context.uWord(1u))
        val isZero = icmp(decremented, LlvmIntPredicate.EQUAL, context.uWord(0u))
        conditionalBranch(isZero, ifTrue = {
            callIntrinsic(nullWeakReferences, listOf(objectPtr))
            val typeinfoPtr = objectPtr.anyValueBase()
                .member { typeinfo }
                .get()
                .dereference()
            val finalizerFn = getelementptr(typeinfoPtr)
                .member { anyValueVirtuals }
                .member { finalizeFunction }
                .get()
                .dereference()

            call(finalizerFn, EmergeAnyValueVirtualsType.finalizeFunctionType, listOf(objectPtr))

            concludeBranch()
        }, ifFalse = {
            store(decremented, referenceCountPtr)
            concludeBranch()
        })

        retVoid()
    }
}

private val dropNullableReferenceFunction = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.platform.dropNullableReference",
    LlvmVoidType
) {
    instructionAliasAttributes()

    val objectPtr by param(PointerToAnyEmergeValue)

    body {
        conditionalBranch(
            condition = isNull(objectPtr),
            ifTrue = {
                retVoid()
            }
        )

        callIntrinsic(dropReferenceFunction, listOf(objectPtr))
        retVoid()
    }
}

/**
 * @param isNullable whether, according to the type information given by the frontend ([IrType.isNullable]),
 * the reference is nullable. If true, a runtime null-check will be emitted.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
internal fun LlvmValue<LlvmPointerType<out EmergeHeapAllocated>>.afterReferenceDropped(
    isNullable: Boolean,
) {
    if (isNullable) {
        callIntrinsic(dropNullableReferenceFunction, listOf(this@afterReferenceDropped))
    } else {
        callIntrinsic(dropReferenceFunction, listOf(this@afterReferenceDropped))
    }
}

/**
 * A no-op iff this value is not a reference to an object, e.g. a primitive that is not boxed.
 *
 * Otherwise, emits a call to [dropReferenceFunction], potentially guarded by a null-check if [IrType.isNullable]
 * is `true`.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
internal fun LlvmValue<LlvmType>.afterReferenceDropped(
    emergeType: IrType,
) {
    if (emergeType.autoboxer === Autoboxer.ArraySlice && type == EmergeArraySliceType) {
        @Suppress("UNCHECKED_CAST")
        (this as LlvmValue<EmergeArraySliceType>).sliceBase.afterReferenceDropped(isNullable = true)
        return
    }
    if (!isReferenceTo(emergeType)) {
        return
    }

    this.reinterpretAs(PointerToAnyEmergeValue).afterReferenceDropped(emergeType.isNullable)
}

/**
 * `throw` has no token to read the stack trace of the throwable with; the runtime lends the one it holds.
 */
internal val fillStackTraceOnThrow = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid>(
    EmergeConstants.UnwindModule.FILL_STACK_TRACE_ON_THROW_FN_NAME.toString(),
    EmergeFallibleCallResult.OfVoid,
) {
    functionAttribute(LlvmFunctionAttribute.AlwaysInline)

    val throwable by param(PointerToAnyEmergeValue)

    body {
        @Suppress("UNCHECKED_CAST")
        ret(call(
            context.fillStackTraceUsingCollectorFunction as LlvmFunction<EmergeFallibleCallResult.OfVoid>,
            listOf(throwable, context.runtimeStackTraceCollectorSlot.dereference()),
        ))
    }
}

internal val collectStackTrace = KotlinLlvmFunction.define<EmergeLlvmContext, _>(
    "emerge.core.unwind.collectStackTrace",
    EmergeFallibleCallResult(PointerToAnyEmergeValue),
) {
    functionAttribute(LlvmFunctionAttribute.NoRecurse)
    functionAttribute(LlvmFunctionAttribute.AlwaysInline)

    // the token; it only proves that the caller may see stack traces
    @Suppress("UNUSED_VARIABLE")
    val collector by param(PointerToAnyEmergeValue)
    val nFrames by param(LlvmU32Type)
    val includeRuntimeFrames by param(LlvmBooleanType)

    body {
        ret(call(context.collectStackTraceImpl, listOf(nFrames, includeRuntimeFrames)))
    }
}

/**
 * for print-debugging intrinsics, is not supposed to be used in productive code
 */
internal fun BasicBlockBuilder<*, *>.debugPrint(msg: String) {
    val writeFnValue = Llvm.LLVMGetNamedFunction(context.module, "write") ?: throw CodeGenerationException("Function write not defined in module")
    val writeFn = LlvmFunction(LlvmConstant(writeFnValue, LlvmFunctionAddressType), LlvmFunctionType(LlvmVoidType, listOf(
        LlvmU32Type,
        LlvmPointerType(LlvmS8Type),
        EmergeUWordType,
    )))
    val msgBytes = (msg + "\n").toByteArray()
    val dataConstant = LlvmArrayType(msgBytes.size.toLong(), LlvmS8Type).buildConstantIn(context, msgBytes.map { context.s8(it) })
    val dataGlobal = context.addGlobal(dataConstant, LlvmThreadLocalMode.LOCAL_EXEC)
    call(writeFn, listOf(
        context.s32(1),
        getelementptr(dataGlobal)
            .index(context.uWord(0u))
            .get(),
        context.uWord(msgBytes.size.toULong()),
    ))
}

/**
 * for print-debugging intrinsics, is not supposed to be used in productive code
 */
internal fun BasicBlockBuilder<*, *>.debugIsNull(prefix: String, ptr: LlvmValue<LlvmPointerType<*>>) {
    conditionalBranch(
        condition = isNull(ptr),
        ifTrue = { debugPrint("$prefix is null"); concludeBranch() },
        ifFalse = { debugPrint("$prefix is not null"); concludeBranch() }
    )
}