package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.backend.api.TargetOptions
import com.fasterxml.jackson.annotation.JsonProperty
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import io.github.tmarsteel.emerge.common.config.ExistingFileDeserializer
import java.nio.file.Path

/**
 * Compiles for linux with glibc and the nongnu libunwind; there is one subclass per machine architecture.
 */
abstract class GlibcBackend : LinuxBackend<GlibcBackend.ToolchainConfig>() {
    final override val toolchainConfigKClass = ToolchainConfig::class

    final override val isNative: Boolean get() = HostMachine.isLinux && HostMachine.architecture == targetTriple.substringBefore('-')

    /**
     * Where the executables this backend builds look for the dynamic linker at runtime.
     */
    protected abstract val runtimeDynamicLinker: UnixPath

    override fun link(
        linker: LinuxLinker,
        toolchainConfig: ToolchainConfig,
        options: TargetOptions,
        objectFiles: List<Path>,
        executableFile: Path,
    ) {
        linker.linkObjectFilesToELF(
            listOf(
                // here is what all of these object files are for:
                // https://dev.gentoo.org/~vapier/crt.txt
                toolchainConfig.staticLibs.sCrt1ObjectFile,
                toolchainConfig.staticLibs.crtBeginSharedObjectFile,
                *objectFiles.toTypedArray(),
                toolchainConfig.staticLibs.crtEndSharedObjectFile,
                toolchainConfig.staticLibs.libUnwindObjectFile,
            ),
            executableFile,
            positionIndependentExecutable = options.positionIndependentExecutable,
            dynamicallyLinkAtRuntime = listOf("c"),
            runtimeDynamicLinker = runtimeDynamicLinker,
            libraryPaths = listOf(
                toolchainConfig.staticLibs.libCSharedObject,
            ).map { it.parent }.distinct(),
            asNeededSharedObjects = listOf(
                toolchainConfig.staticLibs.dynamicLinkerSharedObject,
            ),
        )
    }

    companion object {
        /**
         * The symbol name overrides for the platform-module functions that bind to libunwind, which prefixes its symbols
         * with the architecture it was built for, e.g. `_Ux86_64_step`.
         *
         * Find these by calling the c-pre-processor on libunwind.h.
         *
         * @param architecture as libunwind spells it in its symbols, e.g. `x86_64` or `aarch64`
         */
        fun libunwindSymbolNameOverrides(architecture: String): Map<CanonicalElementName.Function, String> {
            return mapOf(
                "unw_init_local" to "init_local",
                "unw_step" to "step",
                "unw_get_proc_name" to "get_proc_name",
                "unw_get_proc_info" to "get_proc_info",
                "unw_get_reg" to "get_reg",
            ).mapKeys { (emergeName, _) ->
                CanonicalElementName.Function(EmergeConstants.PlatformModule.NAME, emergeName)
            }.mapValues { (_, libunwindName) ->
                "_U${architecture}_$libunwindName"
            }
        }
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
        data class StaticLibsConfig(
            @param:JsonProperty("crtbeginS")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val crtBeginSharedObjectFile: Path,

            @param:JsonProperty("crtendS")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val crtEndSharedObjectFile: Path,

            @param:JsonProperty("Scrt1")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val sCrt1ObjectFile: Path,

            @param:JsonProperty("libcSO")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val libCSharedObject: Path,

            @param:JsonProperty("libunwind")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val libUnwindObjectFile: Path,

            /**
             * The dynamic linker, which exports what libc.so leaves to it - on aarch64 that includes
             * `__stack_chk_guard`. A programs interpreter is the one installed on the machine it runs on, named by
             * [runtimeDynamicLinker]; this one is only here to link against.
             */
            @param:JsonProperty("ldSO")
            @param:JsonDeserialize(using = ExistingFileDeserializer::class)
            val dynamicLinkerSharedObject: Path,
        )
    }
}
