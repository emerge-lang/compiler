package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.LinkingException
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.ModuleOwnership
import io.github.tmarsteel.emerge.backend.llvm.assignVirtualFunctionHashes
import io.github.tmarsteel.emerge.backend.llvm.autoboxer
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmCompiler
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmContext
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmTarget
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.PassBuilderOptions
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.RuntimeSymbols
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmVerifierFailureAction
import io.github.tmarsteel.emerge.backend.llvm.packagesSeq
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import com.sun.jna.ptr.PointerByReference
import java.nio.file.Path
import kotlin.io.path.createDirectories
import kotlin.io.path.deleteIfExists
import kotlin.io.path.isRegularFile

/**
 * Compiles to an ELF executable for the linux kernel. Everything that differs between the C libraries and the machine
 * architectures is left to the subclasses.
 */
abstract class LinuxBackend<TC : LinuxBackend.ToolchainConfig> : EmergeBackend<TC, LinuxBackend.ProjectConfig> {
    /**
     * The LLVM target triple to compile for; unless [targetName] is overridden, it is also the name this backend is
     * configured under.
     */
    abstract val targetTriple: String

    override val targetName: String get() = targetTriple

    final override val projectConfigKClass = ProjectConfig::class

    /**
     * Makes [targetTriple] available to LLVM; the LLVM target registry only holds the architectures that were
     * explicitly initialized.
     */
    protected abstract fun initializeLlvmTarget()

    /**
     * The symbols that functions from the platform module bind to, for the ones whose symbol name depends on the
     * target.
     */
    protected abstract val functionSymbolNameOverrides: Map<CanonicalElementName.Function, String>

    /**
     * A hook for intrinsics that are specific to the architecture or the C library, called after all emerge code has been registered and defined.
     */
    protected open fun registerArchitectureSpecificIntrinsics(llvmContext: EmergeLlvmContext) {}

    /**
     * Links the compiled emerge code with what the C library and the unwinder need to make it an executable
     */
    protected abstract fun link(
        linker: LinuxLinker,
        toolchainConfig: TC,
        projectConfig: ProjectConfig,
        objectFiles: List<Path>,
        executableFile: Path,
    )

    override fun getTargetSpecificModules(toolchainConfig: TC, projectConfig: ProjectConfig): Iterable<ConfigModuleDefinition> {
        return listOf(
            ConfigModuleDefinition(FFIC_MODULE_NAME, toolchainConfig.ffiCSources),
            ConfigModuleDefinition(LIBC_MODULE_NAME, toolchainConfig.libcSources, uses = setOf(FFIC_MODULE_NAME)),
            ConfigModuleDefinition(EmergeConstants.PlatformModule.NAME, toolchainConfig.platformSources, uses = setOf(FFIC_MODULE_NAME, LIBC_MODULE_NAME)),
        )
    }

    private fun getObjectFile(projectConfig: ProjectConfig, unit: CompilationUnit): Path {
        val modulesDirectory = projectConfig.outputDirectory.resolve("modules")
        return when (unit) {
            is CompilationUnit.WholeProgram -> projectConfig.outputDirectory.resolve("out.o")
            is CompilationUnit.Builtins -> modulesDirectory.resolve("builtins.o")
            is CompilationUnit.SingleModule -> modulesDirectory.resolve("${unit.module}.o")
        }.toAbsolutePath()
    }

    override fun compile(toolchainConfig: TC, projectConfig: ProjectConfig, softwareContext: IrSoftwareContext, unit: CompilationUnit) {
        Llvm.loadNativeLibrary(toolchainConfig.llvmInstallationDirectory)
        initializeLlvmTarget()

        val objectFile = getObjectFile(projectConfig, unit)
        objectFile.parent.createDirectories()
        // should compiling fail, linking must not pick up the outdated one
        objectFile.deleteIfExists()

        val ownership = ModuleOwnership.of(softwareContext, unit)
        EmergeLlvmContext.createDoAndDispose(LlvmTarget.fromTriple(targetTriple), projectConfig.emitDebugInfo, ownership) { llvmContext ->
            generateCode(softwareContext, llvmContext)
            compileToObjectFile(toolchainConfig, llvmContext, objectFile)
        }
    }

    override fun getModuleInterfaceFile(projectConfig: ProjectConfig, unit: CompilationUnit): Path {
        val objectFile = getObjectFile(projectConfig, unit)
        return objectFile.resolveSibling(objectFile.fileName.toString().removeSuffix(".o") + ".emi")
    }

    override fun link(
        toolchainConfig: TC,
        projectConfig: ProjectConfig,
        units: List<CompilationUnit>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
    ) {
        val missingUnits = units.filterNot { getObjectFile(projectConfig, it).isRegularFile() }
        if (missingUnits.isNotEmpty()) {
            throw LinkingException(missingUnits.joinToString(
                prefix = "Some modules have to be compiled before linking:\n",
                transform = { "  ${it.modules.joinToString()} (${getObjectFile(projectConfig, it)} is missing)" },
                separator = "\n",
            ))
        }

        Llvm.loadNativeLibrary(toolchainConfig.llvmInstallationDirectory)
        initializeLlvmTarget()

        val initializerObjectFile = projectConfig.outputDirectory.resolve("module-initializers.o").toAbsolutePath()
        LlvmContext(LlvmTarget.fromTriple(targetTriple)).use { llvmContext ->
            defineInitializerOfAllModules(llvmContext, modulesInInitializationOrder)
            compileToObjectFile(toolchainConfig, llvmContext, initializerObjectFile)
        }

        try {
            link(
                LinuxLinker.fromLlvmInstallationDirectory(toolchainConfig.llvmInstallationDirectory),
                toolchainConfig,
                projectConfig,
                units.map { getObjectFile(projectConfig, it) } + listOf(initializerObjectFile),
                projectConfig.outputDirectory.resolve("runnable").toAbsolutePath(),
            )
        } catch (ex: LinuxLinkerException) {
            // the wording of LLVMs and GNUs linker, respectively
            val aboutMain = ex.message!!.lines().filter { RuntimeSymbols.MAIN in it }
            if (aboutMain.any { "duplicate symbol" in it || "multiple definition" in it }) {
                throw LinkingException("Found multiple main functions! Only one of the modules can have one.", ex)
            }
            if (aboutMain.any { "undefined" in it }) {
                throw LinkingException("None of the modules has a main function.", ex)
            }
            throw ex
        }
    }

    private fun defineInitializerOfAllModules(llvmContext: LlvmContext, modulesInInitializationOrder: List<CanonicalElementName.Package>) {
        val moduleInitializers = modulesInInitializationOrder.map {
            llvmContext.declareFunction(RuntimeSymbols.moduleInitializer(it), LlvmFunctionType(LlvmVoidType, emptyList()))
        }
        KotlinLlvmFunction
            .define<LlvmContext, _>(RuntimeSymbols.INITIALIZE_ALL_MODULES, LlvmVoidType, LlvmLinkage.EXTERNAL) {
                body {
                    moduleInitializers.forEach { call(it, emptyList()) }
                    retVoid()
                }
            }
            .declareInContext(llvmContext)
            .defineBody()
        llvmContext.addDebugInfoModuleFlags()
    }

    /**
     * Also writes the LLVM IR next to [objectFile], for debugging the compiler.
     */
    private fun compileToObjectFile(toolchainConfig: TC, llvmContext: LlvmContext, objectFile: Path) {
        val baseName = objectFile.fileName.toString().removeSuffix(".o")
        val bitcodeFile = objectFile.resolveSibling("$baseName.bc")
        optimizeAndWriteBitcodeFile(llvmContext, objectFile.resolveSibling("$baseName.ll"), bitcodeFile)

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

        LlvmCompiler.fromLlvmInstallationDirectory(toolchainConfig.llvmInstallationDirectory).compileBitcodeFile(
            bitcodeFile,
            objectFile,
        )
    }

    private fun generateCode(softwareContext: IrSoftwareContext, llvmContext: EmergeLlvmContext) {
        softwareContext.assignVirtualFunctionHashes()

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

        llvmContext.verifyAllIntrinsicsImplemented(targetName)

        softwareContext.packagesSeq
            .flatMap { it.classes }
            .filter { it.autoboxer !is Autoboxer.PrimitiveType }
            .forEach(llvmContext::defineClassStructure)

        softwareContext.packagesSeq
            .flatMap { it.variables }
            .forEach {
                llvmContext.registerGlobal(it)
            }

        val ownedPackages = softwareContext.packagesSeq.filter { llvmContext.ownership.isOwned(it.name) }
        ownedPackages
            .flatMap { it.functions }
            .flatMap { it.overloads }
            .filter { it.implementation == IrFunction.Implementation.EMERGE }
            .forEach(llvmContext::defineFunctionBody)

        ownedPackages
            .flatMap { it.interfaces }
            .flatMap { it.memberFunctions }
            .flatMap { it.overloads }
            .filter { it.implementation == IrFunction.Implementation.EMERGE }
            .forEach(llvmContext::defineFunctionBody)

        ownedPackages
            .flatMap { it.classes }
            .forEach { clazz ->
                clazz.memberFunctions
                    .flatMap { it.overloads }
                    .filter { it.implementation == IrFunction.Implementation.EMERGE }
                    .forEach(llvmContext::defineFunctionBody)
            }

        if (llvmContext.ownership.ownsRuntime) {
            registerArchitectureSpecificIntrinsics(llvmContext)
            llvmContext.registerIntrinsic(EmergeEntrypoint)
        }
        if (llvmContext.hasMainFunction) {
            llvmContext.registerIntrinsic(EmergeMainWrapper)
        }
        llvmContext.complete()
    }

    private fun optimizeAndWriteBitcodeFile(llvmContext: LlvmContext, irFile: Path, bitcodeFile: Path) {
        val errorMessageRef = PointerByReference()
        if (Llvm.LLVMPrintModuleToFile(
            llvmContext.module,
            irFile.toString(),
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

        if (Llvm.LLVMWriteBitcodeToFile(llvmContext.module, bitcodeFile.toString()) != 0) {
            throw CodeGenerationException("Failed to write LLVM bitcode to $bitcodeFile")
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
    }

    interface ToolchainConfig {
        val ffiCSources: Path
        val libcSources: Path
        val platformSources: Path
        val llvmInstallationDirectory: Path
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
