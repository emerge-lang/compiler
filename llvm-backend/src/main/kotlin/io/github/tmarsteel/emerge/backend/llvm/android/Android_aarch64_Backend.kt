package io.github.tmarsteel.emerge.backend.llvm.android

import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxBackend
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxLinker
import io.github.tmarsteel.emerge.backend.llvm.linux.UnixPath
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import java.nio.file.Path

/**
 * Compiles command line executables for android, against the C library (bionic) and the LLVM libunwind of the NDK.
 */
class Android_aarch64_Backend : LinuxBackend<Android_aarch64_Backend.ToolchainConfig>() {
    override val targetName = "aarch64-linux-android"

    /**
     * The API level has to be in there: LLVM emulates thread locals for anything older than 29, which needs a runtime
     * library.
     */
    override val targetTriple = "$targetName$API_LEVEL"

    override val toolchainConfigKClass = ToolchainConfig::class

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

    override fun link(
        linker: LinuxLinker,
        toolchainConfig: ToolchainConfig,
        projectConfig: ProjectConfig,
        objectFile: Path,
        executableFile: Path,
    ) {
        if (!projectConfig.positionIndependentExecutable) {
            throw CodeGenerationException("Android only runs position independent executables; remove position-independent-executable: false from the project config for $targetName")
        }

        val ndk = AndroidNdk.locate(toolchainConfig.ndkDirectory)
        linker.linkObjectFilesToELF(
            listOf(
                // also aligns the thread local storage the way bionic demands it
                ndk.getSysrootLibrary(targetName, API_LEVEL, "crtbegin_dynamic.o"),
                objectFile,
                ndk.getLibunwind("aarch64"),
                ndk.getSysrootLibrary(targetName, API_LEVEL, "crtend_android.o"),
            ),
            executableFile,
            positionIndependentExecutable = true,
            runtimeDynamicLinker = UnixPath("/system/bin/linker64"),
            asNeededSharedObjects = listOf(
                ndk.getSysrootLibrary(targetName, API_LEVEL, "libc.so"),
                ndk.getSysrootLibrary(targetName, API_LEVEL, "libdl.so"),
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
         * Where the android NDK is installed; see [AndroidNdk.locate] for what happens if it is missing. Whether it
         * is there is only checked when it is needed, so that it doesn't get in the way of the other targets.
         */
        val ndkDirectory: Path? = null,
    ) : LinuxBackend.ToolchainConfig

    companion object {
        /**
         * The lowest API level the executables run on. 30 is the first one with renameat2.
         */
        private const val API_LEVEL = 30
    }
}
