package io.github.tmarsteel.emerge.backend.llvm.android

import com.fasterxml.jackson.annotation.JsonProperty
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxBackend
import io.github.tmarsteel.emerge.backend.llvm.linux.LinuxLinker
import io.github.tmarsteel.emerge.backend.llvm.linux.UnixPath
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import io.github.tmarsteel.emerge.common.config.ExistingFileDeserializer
import java.nio.file.Path

/**
 * Compiles command line executables for android, against the C library (bionic) and the LLVM libunwind of the NDK.
 */
class Android_aarch64_Backend : LinuxBackend<Android_aarch64_Backend.ToolchainConfig>() {
    override val targetName = "aarch64-linux-android"

    /**
     * The number is the lowest API level the executables run on. 30 is the first one with renameat2. The number has to
     * be there: LLVM emulates thread locals for anything older than 29, which needs a runtime library.
     */
    override val targetTriple = "aarch64-linux-android30"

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

        linker.linkObjectFilesToELF(
            listOf(
                // also aligns the thread local storage the way bionic demands it
                toolchainConfig.staticLibs.crtBeginDynamicObjectFile,
                objectFile,
                toolchainConfig.staticLibs.libUnwindArchive,
                toolchainConfig.staticLibs.crtEndObjectFile,
            ),
            executableFile,
            positionIndependentExecutable = true,
            runtimeDynamicLinker = UnixPath("/system/bin/linker64"),
            asNeededSharedObjects = listOf(
                toolchainConfig.staticLibs.libCSharedObject,
                toolchainConfig.staticLibs.libDlSharedObject,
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

        val staticLibs: StaticLibsConfig,
    ) : LinuxBackend.ToolchainConfig {
        /**
         * All of these are in the NDK, see docs/toolchain-without-bazel.md
         */
        data class StaticLibsConfig(
            @param:JsonProperty("crtbeginDynamic")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val crtBeginDynamicObjectFile: Path,

            @param:JsonProperty("crtendAndroid")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val crtEndObjectFile: Path,

            @param:JsonProperty("libcSO")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val libCSharedObject: Path,

            @param:JsonProperty("libdlSO")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val libDlSharedObject: Path,

            @param:JsonProperty("libunwind")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val libUnwindArchive: Path,
        )
    }
}
