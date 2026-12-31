package io.github.tmarsteel.emerge.backend.api

import java.nio.file.Path
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import kotlin.reflect.KClass

/**
 * @param ToolchainConfig a class describing the target configuration for this backend: the host tools and target
 * resources needed to compile and link on the computer the compiler is running on.
 */
interface EmergeBackend<ToolchainConfig : Any> {
    /**
     * The target that this backend compiles, e.g. x86_64-pc-linux-gnu
     */
    val targetName: String

    /**
     * Whether this target's OS and architecture match the host's. Other compatibility requirements may also apply;
     * this does not account for emulation or compatibility layers.
     */
    val isNative: Boolean

    /** The class of the target configuration used by this backend. */
    val toolchainConfigKClass: KClass<ToolchainConfig>

    fun getTargetSpecificModules(toolchainConfig: ToolchainConfig): Iterable<ConfigModuleDefinition>

    /**
     * Generates the code of all the modules in [unit], for [link] to pick up later.
     *
     * Several modules can have a `main` function. Each of them provides what [link] needs to call it; which one starts
     * the program is decided by [CompilationUnit.entrypointModule], or by [link].
    *
     * @param softwareContext in addition to the modules of the [unit], has to contain all modules that these depend on,
     * directly or transitively.
     * @param objectFile where to put the code; its directory exists. Files with intermediate results go next to it.
     */
    @Throws(CodeGenerationException::class)
    fun compile(toolchainConfig: ToolchainConfig, options: TargetOptions, softwareContext: IrSoftwareContext, unit: CompilationUnit, objectFile: Path)

    /**
     * Builds the program from what [compile] produced, possibly in earlier runs of the toolchain.
     *
     * @param objectFiles as given to [compile], for all the modules of the program
     * @param modulesInInitializationOrder all modules of the program. The global variables of a module are initialized
     * after those of the modules before it.
     * @param entrypointModule the module whose `main` function starts the program. It has to have one.
     * @param executableFile where to put the program; its directory exists. Files with intermediate results go next to it.
     * @throws LinkingException if the [objectFiles] don't make up a complete program
     */
    @Throws(CodeGenerationException::class)
    fun link(
        toolchainConfig: ToolchainConfig,
        options: TargetOptions,
        objectFiles: List<Path>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
        entrypointModule: CanonicalElementName.Package,
        executableFile: Path,
    )
}