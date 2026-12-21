package io.github.tmarsteel.emerge.backend.llvm.linux_aarch64

import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxBackend
import io.github.tmarsteel.emerge.backend.llvm.linux.UnixPath
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class Linux_aarch64_Backend : LinuxBackend() {
    override val targetTriple = "aarch64-unknown-linux-gnu"

    override val runtimeDynamicLinker = UnixPath("/lib/ld-linux-aarch64.so.1")

    override fun initializeLlvmTarget() {
        Llvm.LLVMInitializeAArch64TargetInfo()
        Llvm.LLVMInitializeAArch64Target()
        Llvm.LLVMInitializeAArch64TargetMC()
        Llvm.LLVMInitializeAArch64AsmPrinter()
        Llvm.LLVMInitializeAArch64AsmParser()
    }

    override val functionSymbolNameOverrides = libunwindSymbolNameOverrides("aarch64") + mapOf(
        // libunwinds aarch64 unw_getcontext is a macro with inline assembly, so there is no symbol to bind to.
        // glibcs getcontext takes its place: it writes the registers libunwind reads to the same offsets, as
        // unw_tdep_context_t is ucontext_t with a smaller trailing __reserved area. unwind_context_size hands out
        // buffers of glibcs size, the larger of the two.
        CanonicalElementName.Function(
            EmergeConstants.PlatformModule.NAME,
            "unw_getcontext",
        ) to "getcontext",
    )

    // no equivalent of x86_64s _Ux86_64_setcontext shim: libunwinds aarch64 resume code calls glibcs setcontext
    // itself, so nothing references a _Uaarch64_setcontext symbol
}
