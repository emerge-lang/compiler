package io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU64Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord

/*
The layout of `struct stat` differs between the architectures, so the emerge code in the linux libc module cannot
spell it out. These intrinsics hand out the parts of it that differ; the fields that sit at the same offset
everywhere (st_dev at word 0, st_ino at word 1, st_size at word 6) are read by the emerge code directly.

x86_64 (glibc, asm/stat.h):            aarch64 (glibc and bionic, asm-generic/stat.h):
   0 st_dev      (64 bit)                 0 st_dev      (64 bit)
   8 st_ino      (64 bit)                 8 st_ino      (64 bit)
  16 st_nlink    (64 bit)                16 st_mode     (32 bit)
  24 st_mode     (32 bit)                20 st_nlink    (32 bit)
  28 st_uid, 32 st_gid, 36 pad           24 st_uid, 28 st_gid
  40 st_rdev     (64 bit)                32 st_rdev, 40 pad
  48 st_size     (64 bit)                48 st_size     (64 bit)
  56 st_blksize, 64 st_blocks            56 st_blksize, 60 pad, 64 st_blocks
  72..119 atime/mtime/ctime              72..119 atime/mtime/ctime
  120..143 unused                        120..127 unused
  144 bytes in total = 18 words          128 bytes in total = 16 words
*/

/**
 * The size a buffer for one `struct stat` needs to have, in 64 bit words.
 */
internal val statSizeInWords = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.linux.libc.statSizeInWords",
    EmergeUWordType,
) {
    body {
        ret(context.uWord(when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> 18u
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> 16u
            else -> throw CodeGenerationException("unsupported target")
        }))
    }
}

/**
 * Reads the `st_mode` field out of a buffer that `fstat` and friends filled.
 */
internal val statMode = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmU64Type>(
    "emerge.linux.libc.statMode",
    LlvmU64Type,
) {
    val statBuf by param(pointerTo(LlvmVoidType))
    body {
        ret(read32BitFieldAsU64(statBuf, when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> 24u
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> 16u
            else -> throw CodeGenerationException("unsupported target")
        }))
    }
}

/**
 * Reads the `st_nlink` field out of a buffer that `fstat` and friends filled.
 */
internal val statLinkCount = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmU64Type>(
    "emerge.linux.libc.statLinkCount",
    LlvmU64Type,
) {
    val statBuf by param(pointerTo(LlvmVoidType))
    body {
        when (context.target.triple) {
            // 64 bits wide here, so it cannot be read with read32BitFieldAsU64
            "x86_64-pc-linux-gnu" -> {
                val field = getelementptr(
                    statBuf.reinterpretAs(pointerTo(LlvmU64Type)),
                    context.s32(2),
                ).get()
                ret(field.dereference())
            }
            "aarch64-unknown-linux-gnu", "aarch64-linux-android30" -> ret(read32BitFieldAsU64(statBuf, 20u))
            else -> throw CodeGenerationException("unsupported target")
        }
    }
}

/**
 * @param byteOffset offset of the field within `struct stat`; must be a multiple of 4
 */
private fun BasicBlockBuilder<EmergeLlvmContext, *>.read32BitFieldAsU64(
    statBuf: LlvmValue<out LlvmPointerType<*>>,
    byteOffset: UInt,
): LlvmValue<LlvmU64Type> {
    check(byteOffset % 4u == 0u)
    val field = getelementptr(
        statBuf.reinterpretAs(pointerTo(LlvmU32Type)),
        context.s32((byteOffset / 4u).toInt()),
    ).get()
    return enlargeUnsigned(field.dereference(), LlvmU64Type)
}
