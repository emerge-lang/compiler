package io.github.tmarsteel.emerge.backend.llvm.linux_x86_64

import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.linux.GlibcBackend
import io.github.tmarsteel.emerge.backend.llvm.linux.UnixPath
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class Linux_x68_64_Backend : GlibcBackend() {
    override val targetTriple = "x86_64-pc-linux-gnu"

    override val runtimeDynamicLinker = UnixPath("/usr/lib64/ld-linux-x86-64.so.2")

    override fun initializeLlvmTarget() {
        Llvm.LLVMInitializeX86TargetInfo()
        Llvm.LLVMInitializeX86Target()
        Llvm.LLVMInitializeX86TargetMC()
        Llvm.LLVMInitializeX86AsmPrinter()
        Llvm.LLVMInitializeX86AsmParser()
    }

    override val functionSymbolNameOverrides = libunwindSymbolNameOverrides("x86_64") + mapOf(
        // on x86_64, unw_tdep_context_t is ucontext_t, so glibcs getcontext fills a context libunwind can read
        CanonicalElementName.Function(
            EmergeConstants.PlatformModule.NAME,
            "unw_getcontext",
        ) to "getcontext",
    )

    override fun registerArchitectureSpecificIntrinsics(llvmContext: EmergeLlvmContext) {
        // libunwinds x86_64 resume code references this symbol, but the generic (_U-prefixed) part of
        // libunwind-x86_64.a does not define it; it only goes into the local-only (_UL-prefixed) objects
        llvmContext.registerIntrinsic(KotlinLlvmFunction.define("_Ux86_64_setcontext", LlvmS32Type, LlvmLinkage.EXTERNAL) {
            val contextPtr by param(pointerTo(LlvmVoidType))
            body {
                val setctxfnaddr = context.getNamedFunctionAddress("setcontext")!!
                val setctffntype = LlvmFunctionType<LlvmS32Type>(LlvmS32Type, listOf(LlvmPointerType(LlvmVoidType)))
                ret(call(setctxfnaddr, setctffntype, listOf(contextPtr)))
            }
        })
    }
}
