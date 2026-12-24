package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.abortOnException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.afterReferenceDropped
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.panicOnThrowable
import io.github.tmarsteel.emerge.backend.llvm.llvmRef

val EmergeEntrypoint = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmVoidType>("main", LlvmVoidType) {
    body {
        callIntrinsic(context.globalInitializerFn, emptyList())
        callIntrinsic(context.threadInitializerFn, emptyList())
        val mainArguments: List<LlvmValue<*>> = if (context.mainFunctionTakesWorld) {
            // the one instance of the root token there is in this process
            val worldResult = call(context.worldType.irClass.constructor.llvmRef!!, emptyList())
            check(worldResult.type !is EmergeFallibleCallResult<*>) { "the constructor of emerge.platform.World must be nothrow" }
            listOf(worldResult)
        } else {
            emptyList()
        }
        val mainResult = call(context.mainFunction, mainArguments)
        if (mainResult.type is EmergeFallibleCallResult<*>) {
            (mainResult as LlvmValue<EmergeFallibleCallResult<LlvmType>>).abortOnException { exceptionPtr ->
                callIntrinsic(panicOnThrowable, listOf(exceptionPtr))
                unreachable()
            }
        }

        for (world in mainArguments) {
            @Suppress("UNCHECKED_CAST")
            (world as LlvmValue<LlvmPointerType<out EmergeHeapAllocated>>).afterReferenceDropped(isNullable = false)
        }

        call(context.exitFunction, listOf(context.s32(0)))
        retVoid()
    }
}

