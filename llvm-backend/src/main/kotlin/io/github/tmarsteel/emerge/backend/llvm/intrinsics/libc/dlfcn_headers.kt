package io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc

import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmBooleanType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.i1
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext

/**
 * Has `dladdr` look up the executable, by the address of its `main`. Only on android: there, the loader stores the
 * real path of the executable, whereas glibc hands out argv[0].
 */
internal val locateExecutableThroughLoader = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmBooleanType>(
    "emerge.platform.locateExecutableThroughLoader",
    LlvmBooleanType,
) {
    val info by param(pointerTo(LlvmVoidType))
    body {
        if (context.target.triple != "aarch64-linux-android30") {
            return@body ret(context.i1(false))
        }

        val dladdrResult = call(
            context.getNamedFunctionAddress("dladdr")!!,
            LlvmFunctionType(LlvmS32Type, listOf(pointerTo(LlvmVoidType), pointerTo(LlvmVoidType))),
            listOf(context.getNamedFunctionAddress("main")!!, info),
        )
        ret(icmp(dladdrResult, LlvmIntPredicate.NOT_EQUAL, context.s32(0)))
    }
}

/**
 * Reads `dli_fname` from a `Dl_info`
 */
internal val executablePathFromLoader = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<LlvmVoidType>>(
    "emerge.platform.executablePathFromLoader",
    pointerTo(LlvmVoidType),
) {
    val info by param(pointerTo(LlvmVoidType))
    body {
        ret(info.reinterpretAs(pointerTo(pointerTo(LlvmVoidType))).dereference())
    }
}
