package io.github.tmarsteel.emerge.backend.llvm.android

import io.github.tmarsteel.emerge.backend.llvm.linux.HostMachine
import io.github.tmarsteel.emerge.backend.api.TargetOptions
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxBackend
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxLinker
import io.github.tmarsteel.emerge.backend.llvm.linux.UnixPath
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import java.nio.file.Path

/**
 * Compiles command line executables for android, against the C library of android (bionic) and the LLVM
 * libunwind.
 */
class Android_aarch64_Backend : LinuxBackend<Android_aarch64_Backend.ToolchainConfig>() {
    override val targetName = "aarch64-linux-android"

    /**
     * The API level has to be in there: LLVM emulates thread locals for anything older than 29, which needs a runtime
     * library.
     */
    override val targetTriple = "$targetName$API_LEVEL"

    override val toolchainConfigKClass = ToolchainConfig::class

    override val isNative: Boolean get() = HostMachine.isAndroid && HostMachine.architecture == "aarch64"

    override fun initializeLlvmTarget() {
        Llvm.LLVMInitializeAArch64TargetInfo()
        Llvm.LLVMInitializeAArch64Target()
        Llvm.LLVMInitializeAArch64TargetMC()
        Llvm.LLVMInitializeAArch64AsmPrinter()
        Llvm.LLVMInitializeAArch64AsmParser()
    }

    override val functionSymbolNameOverrides = mapOf(
        CanonicalElementName.Function(
            CanonicalElementName.Package(listOf("emerge", "linux", "libc")),
            "errnoLocation",
        ) to "__errno",
    )

    /**
     * Bionic refuses to load an executable whose thread locals have a smaller alignment. The startup code of the NDK
     * takes care of that from API level 29 on, but termux has the one for 24.
     */
    override fun registerArchitectureSpecificIntrinsics(llvmContext: EmergeLlvmContext) {
        val global = llvmContext.addGlobal(llvmContext.s8(0), LlvmThreadLocalMode.LOCAL_DYNAMIC, "_emerge_tls_alignment")
        Llvm.LLVMSetAlignment(global.raw, TLS_ALIGNMENT)
    }

    override fun link(
        linker: LinuxLinker,
        toolchainConfig: ToolchainConfig,
        options: TargetOptions,
        objectFiles: List<Path>,
        executableFile: Path,
    ) {
        if (!options.positionIndependentExecutable) {
            throw CodeGenerationException("Android only runs position independent executables; position-independent-executable must not be false for $targetName")
        }

        val runtimeFiles = AndroidRuntimeFiles.locate(toolchainConfig.ndkDirectory, targetName, "aarch64", API_LEVEL)
        linker.linkObjectFilesToELF(
            listOf(
                runtimeFiles.crtbeginDynamic,
                *objectFiles.toTypedArray(),
                runtimeFiles.libunwind,
                runtimeFiles.crtendAndroid,
            ),
            executableFile,
            positionIndependentExecutable = true,
            runtimeDynamicLinker = UnixPath("/system/bin/linker64"),
            asNeededSharedObjects = listOf(
                runtimeFiles.libc,
                runtimeFiles.libdl,
            ),
        )
    }

    data class ToolchainConfig(
        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        override val ffiCSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        override val libcSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        override val platformSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        override val llvmInstallationDirectory: Path,

        /**
         * Where the android NDK is installed; see [AndroidRuntimeFiles.locate] for what happens if it is missing. Whether it
         * is there is only checked when it is needed, so that it doesn't get in the way of the other targets.
         */
        val ndkDirectory: Path? = null,
    ) : LinuxBackend.ToolchainConfig

    companion object {
        /**
         * The lowest API level the executables run on. 30 is the first one with renameat2.
         */
        private const val API_LEVEL = 30

        private const val TLS_ALIGNMENT = 64
    }
}
