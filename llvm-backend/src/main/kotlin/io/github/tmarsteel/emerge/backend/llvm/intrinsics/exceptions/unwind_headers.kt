package io.github.tmarsteel.emerge.backend.llvm.intrinsics.exceptions

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord

internal val unwindContextSize = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.platform.unwind_context_size",
    EmergeUWordType,
) {
    body {
        when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> {
                /*
                from libunwind headers:
                libunwind-x86_64.h: On x86_64, we can directly use ucontext_t as the unwind context
                libunwind-x86_64.h: typedef ucontext_t unw_tdep_context_t;

                running on this target: sprintf("%lu", sizeof(ucontext_t)) prints 968
                */
                ret(context.uWord(968u))
            }
            else -> throw CodeGenerationException("unsupported target")
        }
    }
}

internal val unwindCursorSize = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.platform.unwind_cursor_size",
    EmergeUWordType,
) {
    body {
        when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> {
                /*
                from libunwind headers:
                unw_word_t is uint64_t
                UNW_TDEP_CURSOR_LEN is 127
                */
                ret(context.uWord(127u * 8u))
            }
            else -> throw CodeGenerationException("unsupported target")
        }
    }
}

/**
 * The register number to hand to `unw_get_reg` to read the instruction pointer of the frame a cursor points at.
 * This is libunwinds `UNW_REG_IP`, which is an enum constant with a target-specific value, not a macro.
 */
internal val unwindRegisterIp = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmS32Type>(
    "emerge.platform.unwind_register_ip",
    LlvmS32Type,
) {
    body {
        when (context.target.triple) {
            "x86_64-pc-linux-gnu" -> {
                // libunwind-x86_64.h: UNW_TDEP_IP is UNW_X86_64_RIP, which is 16
                ret(context.s32(16))
            }
            else -> throw CodeGenerationException("unsupported target")
        }
    }
}
