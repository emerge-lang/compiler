package io.github.tmarsteel.emerge.backend.api

import java.nio.file.Path
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import kotlin.reflect.KClass

/**
 * @param ToolchainConfig a class describing the toolchain-level configuration for this backend. This is information
 * that varies as per the computer the compiler is running on.
 * @param ProjectConfig a class describing the project-level configuration for this backend.
 */
interface EmergeBackend<ToolchainConfig : Any, ProjectConfig : Any> {
    /**
     * The target that this backend compiles, e.g. x86_64-pc-linux-gnu
     */
    val targetName: String

    val toolchainConfigKClass: KClass<ToolchainConfig>
    val projectConfigKClass: KClass<ProjectConfig>

    fun getTargetSpecificModules(toolchainConfig: ToolchainConfig, projectConfig: ProjectConfig): Iterable<ConfigModuleDefinition>

    /**
     * Generates the code of all the modules in [unit], for [link] to pick up later. Where that is stored in between
     * is up to the backend.
     *
     * @param softwareContext in addition to the modules of the [unit], has to contain all modules that these depend on,
     * directly or transitively.
     */
    @Throws(CodeGenerationException::class)
    fun compile(toolchainConfig: ToolchainConfig, projectConfig: ProjectConfig, softwareContext: IrSoftwareContext, unit: CompilationUnit)

    /**
     * @return where to store the interface of the [unit], for compiling the modules that use it; next to what [compile]
     * produces. `null` if this backend doesn't support compiling modules separately.
     */
    fun getModuleInterfaceFile(projectConfig: ProjectConfig, unit: CompilationUnit): Path?

    /**
     * Builds the program from what [compile] produced for the [units], possibly in earlier runs of the toolchain.
     *
     * @param modulesInInitializationOrder all modules of the program. The global variables of a module are initialized
     * after those of the modules before it.
     * @throws LinkingException if the [units] don't make up a complete program
     */
    @Throws(CodeGenerationException::class)
    fun link(
        toolchainConfig: ToolchainConfig,
        projectConfig: ProjectConfig,
        units: List<CompilationUnit>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
    )
}