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
            "aarch64-unknown-linux-gnu" -> {
                /*
                On aarch64, libunwind does not use ucontext_t: libunwind-aarch64.h declares its own
                unw_tdep_context_t, which is a copy of glibcs ucontext_t with a much smaller trailing
                __reserved area (66 * 8 bytes instead of 256 * 16).

                Everything libunwind reads - uc_mcontext.regs, .sp, .pc - sits at the same offset in both, which
                is what lets glibcs getcontext fill the context (see Linux_aarch64_Backend). So the buffer has to
                be the size of glibcs ucontext_t, the larger of the two:
                  uc_flags 8 + uc_link 8 + uc_stack 24 + uc_sigmask 128 = 168, padded to 176 because the
                  following mcontext_t is 16-byte aligned; mcontext_t is fault_address 8 + regs[31] 248 + sp 8 +
                  pc 8 + pstate 8 = 280, padded to 288 for the 16-byte aligned __reserved[256] of __uint128_t,
                  which adds 4096. In total 176 + 288 + 4096 = 4560.
                */
                ret(context.uWord(4560u))
            }
            "aarch64-linux-android30" -> {
                /*
                The NDK has the libunwind of LLVM. __libunwind_config.h: _LIBUNWIND_CONTEXT_SIZE is 66 words.
                LLVM grows this from time to time, so there is some room for newer NDKs.
                */
                ret(context.uWord(128u * 8u))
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
            "aarch64-unknown-linux-gnu" -> {
                /*
                from libunwind headers:
                unw_word_t is uint64_t
                libunwind-aarch64.h: UNW_TDEP_CURSOR_LEN is 250
                */
                ret(context.uWord(250u * 8u))
            }
            "aarch64-linux-android30" -> {
                // __libunwind_config.h: _LIBUNWIND_CURSOR_SIZE is 78 words; for the rest see unwindContextSize
                ret(context.uWord(128u * 8u))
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
            "aarch64-unknown-linux-gnu" -> {
                /*
                libunwind-aarch64.h: UNW_TDEP_IP is UNW_AARCH64_X30, which is 30. That is the link register, not
                UNW_AARCH64_PC (32): libunwind steps along return addresses, so x30 is what identifies the point
                a frame will resume at.
                */
                ret(context.s32(30))
            }
            "aarch64-linux-android30" -> {
                // libunwind.h of LLVM: UNW_REG_IP is -1 on all architectures
                ret(context.s32(-1))
            }
            else -> throw CodeGenerationException("unsupported target")
        }
    }
}
