package io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord

/**
 * The number of the `getdents64` syscall, `__NR_getdents64` in asm/unistd.h
 */
internal val syscallNumberGetdents64 = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.linux.libc.syscallNumberGetdents64",
    EmergeUWordType,
) {
    body {
        ret(context.uWord(when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> 217u
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> 61u
            else -> throw CodeGenerationException("unsupported target")
        }))
    }
}
