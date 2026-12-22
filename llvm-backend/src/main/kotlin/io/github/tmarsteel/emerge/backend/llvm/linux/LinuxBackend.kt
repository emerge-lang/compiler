package io.github.tmarsteel.emerge.backend.llvm.linux

import com.fasterxml.jackson.annotation.JsonProperty
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.assignVirtualFunctionHashes
import io.github.tmarsteel.emerge.backend.llvm.autoboxer
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmCompiler
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmTarget
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.PassBuilderOptions
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmVerifierFailureAction
import io.github.tmarsteel.emerge.backend.llvm.packagesSeq
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import io.github.tmarsteel.emerge.common.config.ExistingFileDeserializer
import com.sun.jna.ptr.PointerByReference
import java.nio.file.Path
import kotlin.io.path.createDirectories

/**
 * Compiles to an ELF executable for linux with glibc. Everything that differs between the machine architectures
 * is left to the subclasses, one per architecture.
 */
abstract class LinuxBackend : EmergeBackend<LinuxBackend.ToolchainConfig, LinuxBackend.ProjectConfig> {
    /**
     * The LLVM target triple to compile for; is also the name this backend is configured under.
     */
    abstract val targetTriple: String

    override val targetName: String get() = targetTriple

    final override val toolchainConfigKClass = ToolchainConfig::class
    final override val projectConfigKClass = ProjectConfig::class

    /**
     * Where the executables this backend builds look for the dynamic linker at runtime.
     */
    protected abstract val runtimeDynamicLinker: UnixPath

    /**
     * Makes [targetTriple] available to LLVM; the LLVM target registry only holds the architectures that were
     * explicitly initialized.
     */
    protected abstract fun initializeLlvmTarget()

    /**
     * The symbols that functions from the platform module bind to, for the ones whose symbol name depends on the
     * architecture. Most of these are libunwind, which prefixes its symbols with the architecture it was built for.
     */
    protected abstract val functionSymbolNameOverrides: Map<CanonicalElementName.Function, String>

    /**
     * A hook for architecture-specific intrinsics, called after all emerge code has been registered and defined.
     */
    protected open fun registerArchitectureSpecificIntrinsics(llvmContext: EmergeLlvmContext) {}

    override fun getTargetSpecificModules(toolchainConfig: ToolchainConfig, projectConfig: ProjectConfig): Iterable<ConfigModuleDefinition> {
        return listOf(
            ConfigModuleDefinition(FFIC_MODULE_NAME, toolchainConfig.ffiCSources),
            ConfigModuleDefinition(LIBC_MODULE_NAME, toolchainConfig.libcSources, uses = setOf(FFIC_MODULE_NAME)),
            ConfigModuleDefinition(EmergeConstants.PlatformModule.NAME, toolchainConfig.platformSources, uses = setOf(FFIC_MODULE_NAME, LIBC_MODULE_NAME)),
        )
    }

    override fun emit(toolchainConfig: ToolchainConfig, projectConfig: ProjectConfig, softwareContext: IrSoftwareContext) {
        Llvm.loadNativeLibrary(toolchainConfig.llvmInstallationDirectory)
        projectConfig.outputDirectory.createDirectories()

        val bitcodeFilePath = projectConfig.outputDirectory.resolve("out.bc").toAbsolutePath()
        writeSoftwareToBitcodeFile(softwareContext, bitcodeFilePath, projectConfig.emitDebugInfo)

        /* we cannot use LLVMTargetMachineEmitToFile because:
        it insists on using .ctor sections for static initializers, but these are LONG deprecated
        the c runtime only looks for init_array sections. For some reason, LLVMTargetMachineEmitToFile
        wants to use .ctors. In C++, one can configure this in the TargetOptions class by setting
        useInitArray to true. Though, there currently is no way to modify the C++ TargetOptions object
        that gets passed to TargetMachine::create via the C interface. I might submit a PR when i feel like
        it. If things like LLVMCreateTargetOptions and LLVMTargetOptionsSetUseInitArray get added to llvm-c,
        this roundtrip through the filesystem can be replaced by a direct call to LLVMTargetMachineEmitToFile.

        I've also read online that LLVMTargetMachineEmitToFile ignores the datalayout string and instead uses
        the default for the target-triple. Not a problem as of writing, since its not customized, but also a bug
        i don't want to have to re-discover when chasing a segfault or something like that...
         */

        val objectFilePath = projectConfig.outputDirectory.resolve("out.o")
        LlvmCompiler.fromLlvmInstallationDirectory(toolchainConfig.llvmInstallationDirectory).compileBitcodeFile(
            bitcodeFilePath,
            objectFilePath,
        )

        val executablePath = projectConfig.outputDirectory.resolve("runnable").toAbsolutePath()
        LinuxLinker.fromLlvmInstallationDirectory(toolchainConfig.llvmInstallationDirectory).linkObjectFilesToELF(
            listOf(
                // here is what all of these object files are for:
                // https://dev.gentoo.org/~vapier/crt.txt
                toolchainConfig.staticLibs.sCrt1ObjectFile,
                toolchainConfig.staticLibs.crtBeginSharedObjectFile,
                objectFilePath,
                toolchainConfig.staticLibs.crtEndSharedObjectFile,
                toolchainConfig.staticLibs.libUnwindObjectFile,
            ),
            executablePath,
            positionIndependentExecutable = projectConfig.positionIndependentExecutable,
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

    private fun writeSoftwareToBitcodeFile(softwareContext: IrSoftwareContext, bitcodeFilePath: Path, emitDebugInfo: Boolean) {
        initializeLlvmTarget()

        softwareContext.assignVirtualFunctionHashes()

        EmergeLlvmContext.createDoAndDispose(LlvmTarget.fromTriple(targetTriple), emitDebugInfo) { llvmContext ->
            softwareContext.packagesSeq
                .flatMap { it.interfaces }
                .forEach(llvmContext::registerBaseType)
            softwareContext.packagesSeq
                .flatMap { it.classes }
                .forEach(llvmContext::registerBaseType)
            softwareContext.packagesSeq
                .flatMap { it.interfaces }
                .flatMap { it.memberFunctions }
                .flatMap { it.overloads }
                .forEach(llvmContext::registerFunction)
            softwareContext.packagesSeq
                .flatMap { it.classes }
                .flatMap { it.memberFunctions }
                .flatMap { it.overloads }
                .forEach {
                    llvmContext.registerFunction(
                        it,
                        symbolNameOverride = functionSymbolNameOverrides[it.canonicalName],
                    )
                }

            softwareContext.packagesSeq
                .flatMap { it.functions }
                .flatMap { it.overloads }
                .forEach {
                    val fn = llvmContext.registerFunction(
                        it,
                        symbolNameOverride = functionSymbolNameOverrides[it.canonicalName]
                    )
                        ?: throw CodeGenerationException("toplevel fn not defined/declared in llvm - what?")

                    storeCoreFunctionReference(llvmContext, it.canonicalName, fn)
                }

            softwareContext.packagesSeq
                .flatMap { it.classes }
                .filter { it.autoboxer !is Autoboxer.PrimitiveType }
                .forEach(llvmContext::defineClassStructure)

            softwareContext.packagesSeq
                .flatMap { it.variables }
                .forEach {
                    llvmContext.registerGlobal(it)
                }

            softwareContext.packagesSeq
                .flatMap { it.functions }
                .flatMap { it.overloads }
                .filter { it.body != null }
                .forEach(llvmContext::defineFunctionBody)

            softwareContext.packagesSeq
                .flatMap { it.interfaces }
                .flatMap { it.memberFunctions }
                .flatMap { it.overloads }
                .filter { it.body != null }
                .forEach(llvmContext::defineFunctionBody)

            softwareContext.modules
                .flatMap { it.packages }
                .flatMap { it.classes }
                .forEach { clazz ->
                    clazz.memberFunctions
                        .flatMap { it.overloads }
                        .filter { it.body != null }
                        .forEach(llvmContext::defineFunctionBody)
                }

            registerArchitectureSpecificIntrinsics(llvmContext)

            // assure the entrypoint is in the object file
            llvmContext.registerIntrinsic(EmergeEntrypoint)
            llvmContext.complete()

            val errorMessageRef = PointerByReference()
            if (Llvm.LLVMPrintModuleToFile(
                llvmContext.module,
                bitcodeFilePath.parent.resolve("out.ll").toString(),
                errorMessageRef
            ) != 0) {
                val errorMessageStr = errorMessageRef.value.getString(0)
                Llvm.LLVMDisposeMessage(errorMessageRef.value)
                throw CodeGenerationException(errorMessageStr)
            }

            if (Llvm.LLVMVerifyModule(llvmContext.module, LlvmVerifierFailureAction.RETURN_STATUS, errorMessageRef) != 0) {
                val errorMessageStr = errorMessageRef.value.getString(0)
                Llvm.LLVMDisposeMessage(errorMessageRef.value)
                throw CodeGenerationException(errorMessageStr)
            }

            PassBuilderOptions().use { pbo ->
                val error = Llvm.LLVMRunPasses(
                    llvmContext.module,
                    "default<O0>",
                    llvmContext.targetMachine.ref,
                    pbo.ref,
                )
                if (error != null) {
                    val errorStrPtr = Llvm.LLVMGetErrorMessage(error)
                    val errorStr = errorStrPtr.getString(0)
                    Llvm.LLVMDisposeErrorMessage(errorStrPtr)
                    throw CodeGenerationException("LLVM passes failed: $errorStr")
                }
            }

            if (Llvm.LLVMWriteBitcodeToFile(llvmContext.module, bitcodeFilePath.toString()) != 0) {
                throw CodeGenerationException("Failed to write LLVM bitcode to $bitcodeFilePath")
            }
        }
    }

    private fun storeCoreFunctionReference(context: EmergeLlvmContext, functionName: CanonicalElementName.Function, fn: LlvmFunction<*>) {
        when (functionName) {
            ALLOCATOR_FUNCTION_NAME -> {
                @Suppress("UNCHECKED_CAST")
                context.allocateFunction = fn as LlvmFunction<LlvmPointerType<LlvmVoidType>>
            }
            FREE_FUNCTION_NAME -> {
                @Suppress("UNCHECKED_CAST")
                context.freeFunction = fn as LlvmFunction<LlvmVoidType>
            }
            EXIT_FUNCTION_NAME -> {
                @Suppress("UNCHECKED_CAST")
                context.exitFunction = fn as LlvmFunction<LlvmVoidType>
            }
            COLLECT_STACK_TRACE_FUNCTION_NAME -> {
                @Suppress("UNCHECKED_CAST")
                context.collectStackTraceImpl = fn as LlvmFunction<EmergeFallibleCallResult<LlvmPointerType<out EmergeHeapAllocated>>>
            }
        }
    }

    companion object {
        private val LIBC_MODULE_NAME = CanonicalElementName.Package(listOf("emerge", "linux", "libc"))
        private val FFIC_MODULE_NAME = CanonicalElementName.Package(listOf("emerge", "ffi", "c"))
        private val ALLOCATOR_FUNCTION_NAME = CanonicalElementName.Function(LIBC_MODULE_NAME, "malloc")
        private val FREE_FUNCTION_NAME = CanonicalElementName.Function(LIBC_MODULE_NAME, "free")
        private val EXIT_FUNCTION_NAME = CanonicalElementName.Function(LIBC_MODULE_NAME, "exit")
        private val COLLECT_STACK_TRACE_FUNCTION_NAME = CanonicalElementName.Function(EmergeConstants.PlatformModule.NAME, "collectStackTrace")

        /**
         * The symbol name overrides for the platform functions that bind to libunwind, which prefixes its symbols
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
        val ffiCSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val libcSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val platformSources: Path,

        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val llvmInstallationDirectory: Path,

        val staticLibs: StaticLibsConfig,
    ) {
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

    data class ProjectConfig(
        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val outputDirectory: Path,

        val emitDebugInfo: Boolean,

        /**
         * Whether the executable can be loaded at any address, which address space layout randomization needs.
         */
        val positionIndependentExecutable: Boolean = true,
    )
}
