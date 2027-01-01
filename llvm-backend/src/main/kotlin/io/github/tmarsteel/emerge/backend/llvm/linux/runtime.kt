package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.abortOnException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeMainParameterKind
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.RuntimeSymbols
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.afterReferenceDropped
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.panicOnThrowable
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.llvmRef

context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun unwrapOrPanic(result: LlvmValue<*>): LlvmValue<*> {
    if (result.type !is EmergeFallibleCallResult<*>) {
        return result
    }

    @Suppress("UNCHECKED_CAST")
    return (result as LlvmValue<EmergeFallibleCallResult<LlvmType>>).abortOnException { exceptionPtr ->
        callIntrinsic(panicOnThrowable, listOf(exceptionPtr))
        unreachable()
    }
}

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
    val argc by param(LlvmS32Type)
    val argv by param(pointerTo(LlvmVoidType))

    body {
        val needsWorld = context.mainFunctionParameters.any {
            it.kind == EmergeMainParameterKind.WORLD || it.kind == EmergeMainParameterKind.ARGV
        }
        val world: LlvmValue<*>? = if (needsWorld) {
            // the one instance of the root token there is in this process; argv conversion also uses it as authority
            val worldResult = call(context.worldType.irClass.constructor.llvmRef!!, emptyList())
            check(worldResult.type !is EmergeFallibleCallResult<*>) { "the constructor of emerge.platform.World must be nothrow" }
            worldResult
        } else {
            null
        }

        val mainArguments = mutableListOf<LlvmValue<*>>()
        for (parameter in context.mainFunctionParameters) {
            when (parameter.kind) {
                EmergeMainParameterKind.WORLD -> mainArguments.add(world!!)
                EmergeMainParameterKind.ARGV -> {
                    val copyResult = call(context.copyArgvFunction, listOf(world!!, argc, argv))
                    mainArguments.add(unwrapOrPanic(copyResult))
                }
            }
        }

        val mainResult = call(context.mainFunction, mainArguments)
        unwrapOrPanic(mainResult)

        for (index in context.mainFunctionParameters.indices.reversed()) {
            val parameter = context.mainFunctionParameters[index]
            if (parameter.kind == EmergeMainParameterKind.ARGV) {
                mainArguments[index].afterReferenceDropped(parameter.type)
            }
        }
        if (world != null) {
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
    val argc by param(LlvmS32Type)
    val argv by param(pointerTo(pointerTo(LlvmVoidType)))

    body {
        callIntrinsic(context.threadInitializerFn, emptyList())
        // defined when linking, with the main function of the program
        val mainType = LlvmFunctionType(LlvmVoidType, listOf(LlvmS32Type, pointerTo(LlvmVoidType)))
        call(
            context.declareFunction(RuntimeSymbols.MAIN, mainType),
            listOf(argc, argv.reinterpretAs(pointerTo(LlvmVoidType))),
        )
        call(context.exitFunction, listOf(context.s32(0)))
        retVoid()
    }
}
