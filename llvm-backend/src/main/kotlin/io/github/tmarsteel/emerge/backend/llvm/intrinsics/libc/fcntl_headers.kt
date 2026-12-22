package io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext

/*
Most of the open flags have the same value everywhere, and the emerge code in the linux libc module spells those
out. These four do not: aarch64 keeps the values that arm has always had, so it swaps them around against the
asm-generic ones that x86_64 uses.

                 x86_64 (asm-generic/fcntl.h)      aarch64 (arch/arm64/.../fcntl.h)
    O_DIRECT       040000 =  16384                    0200000 =  65536
    O_LARGEFILE   0100000 =  32768                    0400000 = 262144
    O_DIRECTORY   0200000 =  65536                     040000 =  16384
    O_NOFOLLOW    0400000 = 131072                    0100000 =  32768

Only the two the file system implementation asks for are here. Note how they are each others opposite number:
spelling out the x86_64 value asks aarch64 for O_DIRECT instead of O_DIRECTORY, and for O_LARGEFILE instead of
O_NOFOLLOW - the first fails the call on a file system that cannot do direct IO, and the second silently drops the
promise that no symbolic link is ever followed.
*/

/**
 * The value of `O_DIRECTORY`, the flag that makes `openat` fail unless what it opened is a directory.
 */
internal val openFlagDirectory = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmS32Type>(
    "emerge.linux.libc.openFlagDirectory",
    LlvmS32Type,
) {
    body {
        ret(context.s32(when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> 65536
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> 16384
            else -> throw CodeGenerationException("unsupported target")
        }))
    }
}

/**
 * The value of `O_NOFOLLOW`, the flag that makes `openat` fail on a symbolic link instead of following it.
 */
internal val openFlagNoFollow = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmS32Type>(
    "emerge.linux.libc.openFlagNoFollow",
    LlvmS32Type,
) {
    body {
        ret(context.s32(when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> 131072
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> 32768
            else -> throw CodeGenerationException("unsupported target")
        }))
    }
}
