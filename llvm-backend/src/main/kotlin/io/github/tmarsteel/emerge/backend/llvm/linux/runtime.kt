package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.abortOnException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.RuntimeSymbols
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.afterReferenceDropped
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.panicOnThrowable
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.llvmRef

/**
 * Belongs into the same object file as the main function of [io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext.mainFunctionModule].
 * Any module can have a main function; which one starts the program is decided when linking, see
 * [io.github.tmarsteel.emerge.backend.llvm.linux.LinuxBackend.link].
 */
internal fun EmergeMainWrapper(module: CanonicalElementName.Package): KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
    RuntimeSymbols.mainWrapper(module),
    LlvmVoidType,
    LlvmLinkage.EXTERNAL,
) {
    body {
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

        retVoid()
    }
}

/**
 * Belongs to the runtime, see [io.github.tmarsteel.emerge.backend.llvm.ModuleOwnership.ownsRuntime]
 */
val EmergeEntrypoint = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmVoidType>("main", LlvmVoidType, LlvmLinkage.EXTERNAL) {
    body {
        callIntrinsic(context.threadInitializerFn, emptyList())
        // defined when linking, with the main function of the program
        call(context.declareFunction(RuntimeSymbols.MAIN, LlvmFunctionType(LlvmVoidType, emptyList())), emptyList())
        call(context.exitFunction, listOf(context.s32(0)))
        retVoid()
    }
}

