package io.github.tmarsteel.emerge.toolchain

import compiler.moduleinterface.InvalidModuleInterfaceException
import compiler.moduleinterface.ModuleInterface
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.TargetOptions
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.toolchain.config.InvalidProjectException
import io.github.tmarsteel.emerge.toolchain.config.ProjectConfig
import java.nio.channels.FileChannel
import java.nio.file.Path
import java.nio.file.StandardOpenOption
import java.time.Duration
import java.time.Instant
import kotlin.io.path.createDirectories
import kotlin.io.path.deleteIfExists
import kotlin.io.path.isRegularFile

/**
 * Compiles a project with a certain profile and for a certain target, in the order that the dependencies between the modules
 * require.
 */
class ProjectCompiler(
    private val project: ProjectConfig,
    profileName: String,
    target: EmergeBackend<*>,
    private val compiler: TargetCompiler,
    /** prints to the standard output */
    private val echo: (Any) -> Unit,
) {
    private val profile = project.getProfile(profileName)
    private val outputDirectory: Path = project.buildDirectory.resolve(target.targetName).resolve(profileName)
    private val modulesDirectory: Path = outputDirectory.resolve(MODULES_DIRECTORY_NAME)
    private val modulesByName: Map<CanonicalElementName.Package, ConfigModuleDefinition> = project.moduleDefinitions.associateBy { it.name }

    init {
        validateProject()
    }

    private fun validateProject() {
        for (name in project.profiles.keys) {
            if (!isFileName(name)) {
                throw InvalidProjectException("The profile $name needs a name that can be used for a directory")
            }
            project.getProfile(name)
        }
        for ((name, module) in modulesByName) {
            compiler.builtinsUnit.modules.firstOrNull { it.containsOrEquals(name) || name.containsOrEquals(it) }?.let {
                throw InvalidProjectException("The name of the module $name conflicts with $it, which comes with the toolchain")
            }
            modulesByName.keys.firstOrNull { it != name && it.containsOrEquals(name) }?.let {
                throw InvalidProjectException("The names of the modules $it and $name conflict: one contains the other")
            }
            module.uses.firstOrNull { it !in modulesByName && it !in compiler.builtinsUnit.modules }?.let {
                throw InvalidProjectException("The module $name uses $it, which is not in the project and doesn't come with the toolchain, either")
            }
        }
        for ((name, executable) in project.executables) {
            if (!isFileName(name) || name == MODULES_DIRECTORY_NAME) {
                throw InvalidProjectException("$name cannot be the name of an executable")
            }
            if (executable.module !in modulesByName) {
                throw InvalidProjectException("The executable $name is made of the module ${executable.module}, which is not in the project")
            }
        }
    }

    /**
     * @param executableNames build only these; if empty, builds everything
     */
    fun compile(executableNames: List<String>) {
        val executables = if (executableNames.isEmpty()) project.executables else {
            executableNames.associateWith {
                project.executables[it]
                    ?: throw InvalidProjectException("There is no executable $it; available: ${project.executables.keys.joinToString()}")
            }
        }

        val startedAt = Instant.now()
        withLockOnOutputDirectory {
            if (profile.wholeProgram) {
                if (executables.isEmpty()) {
                    throw InvalidProjectException("There are no executables in the project, which is all that can be built with whole-program")
                }
                executables.forEach(::compileWholeProgram)
            } else {
                val modules = if (executableNames.isEmpty()) modulesByName.keys else {
                    executables.values.flatMapTo(HashSet()) { getAllModulesOf(it) }
                }
                compileModules(sortByInitializationOrder(modules).filter { it in modules })
                executables.forEach(::linkModules)
            }
        }
        echo("----------")
        echo("total time: ${Duration.between(startedAt, Instant.now()).format()}")
    }

    /** the files in there would get mixed up otherwise, e.g. when an IDE and the user compile at the same time */
    private fun withLockOnOutputDirectory(action: () -> Unit) {
        outputDirectory.createDirectories()
        FileChannel.open(outputDirectory.resolve(".lock"), StandardOpenOption.CREATE, StandardOpenOption.WRITE).use { lockFile ->
            val lock = lockFile.tryLock() ?: run {
                echo("Waiting for another process that builds the same")
                lockFile.lock()
            }
            lock.use { action() }
        }
    }

    /** @return the [modules] and the builtin ones */
    private fun sortByInitializationOrder(modules: Collection<CanonicalElementName.Package>): List<CanonicalElementName.Package> {
        val definitions = compiler.builtinModules + modules.map(modulesByName::getValue)
        return compiler.sortByInitializationOrder(definitions.map { ModuleInterface.Module(it.name, it.uses) })
    }

    /** @return the ones in the project that [module] uses, directly or indirectly */
    private fun getDependenciesOf(module: CanonicalElementName.Package): Set<CanonicalElementName.Package> {
        val dependencies = LinkedHashSet<CanonicalElementName.Package>()
        fun addDependenciesOf(name: CanonicalElementName.Package) {
            modulesByName.getValue(name).uses
                .filter { it in modulesByName }
                .filter(dependencies::add)
                .forEach(::addDependenciesOf)
        }
        addDependenciesOf(module)
        return dependencies
    }

    private fun getAllModulesOf(executable: ProjectConfig.Executable) = getDependenciesOf(executable.module) + executable.module

    private fun filesOf(module: CanonicalElementName.Package) = CompiledModuleFiles.ofModule(modulesDirectory, module)
    private val filesOfBuiltins = CompiledModuleFiles.ofBuiltins(modulesDirectory)

    /**
     * @param modules in an order in which each one comes after its dependencies
     */
    private fun compileModules(modules: List<CanonicalElementName.Package>) {
        val compileBuiltins = !filesOfBuiltins.canBeReused()
        val modulesToCompile = HashSet<CanonicalElementName.Package>()
        for (module in modules) {
            val needsToBeCompiled = compileBuiltins
                || project.modules.getValue(module).assumeChanged
                || modulesByName.getValue(module).uses.any { it in modulesToCompile }
                || !filesOf(module).canBeReused()
            if (needsToBeCompiled) {
                modulesToCompile.add(module)
            }
        }
        // before compiling any: should this be aborted in between, the remaining ones don't fit to the new ones anymore
        modulesToCompile.forEach { filesOf(it).interfaceFile.deleteIfExists() }

        val options = TargetOptions(emitDebugInfo = profile.emitDebugInfo)
        if (compileBuiltins) {
            announce("Compiling the standard library, for the first time with this version of the compiler, target and profile")
            compiler.compile(compiler.builtinsUnit, compiler.builtinModules, options, filesOfBuiltins.objectFile, interfaceFiles = filesOfBuiltins)
        }

        val failedModules = ArrayList<CanonicalElementName.Package>()
        val skippedModules = ArrayList<CanonicalElementName.Package>()
        for (module in modules.filter { it in modulesToCompile }) {
            val dependencies = getDependenciesOf(module)
            if (dependencies.any { it in failedModules }) {
                skippedModules.add(module)
                continue
            }

            announce("Compiling module $module")
            try {
                compiler.compile(
                    CompilationUnit.SingleModule(module),
                    listOf(modulesByName.getValue(module)),
                    options,
                    filesOf(module).objectFile,
                    dependencies = listOf(filesOfBuiltins) + dependencies.map(::filesOf),
                    interfaceFiles = filesOf(module),
                )
            } catch (ex: CompilationAbortedException) {
                // keep going, to report as many errors as possible
                echo(ex.message!!)
                failedModules.add(module)
            }
        }

        if (failedModules.isNotEmpty()) {
            var message = "These modules failed to compile: ${failedModules.joinToString()}"
            if (skippedModules.isNotEmpty()) {
                message += "\nThese use them and were skipped: ${skippedModules.joinToString()}"
            }
            throw CompilationAbortedException(message)
        }
    }

    /**
     * Whether there is a result of an earlier build that this version of the compiler can use. Doesn't look at the sources.
     */
    private fun CompiledModuleFiles.canBeReused(): Boolean {
        if (!interfaceFile.isRegularFile() || !objectFile.isRegularFile()) {
            return false
        }

        return try {
            ModuleInterface.readModules(interfaceFile, COMPILER_VERSION)
            true
        } catch (_: InvalidModuleInterfaceException) {
            false
        }
    }

    private fun linkModules(name: String, executable: ProjectConfig.Executable) {
        announce("Linking $name")
        val modules = getAllModulesOf(executable)
        val interfaces = compiler.reportInvalidInterfaces {
            (modules.map(::filesOf) + filesOfBuiltins).map { ModuleInterface.readModules(it.interfaceFile, COMPILER_VERSION) }.flatten()
        }
        compiler.link(
            (modules.map(::filesOf) + filesOfBuiltins).map { it.objectFile },
            sortByInitializationOrder(modules),
            compiler.determineEntrypoint(interfaces, executable.module),
            TargetOptions(positionIndependentExecutable = executable.positionIndependentExecutable),
            outputDirectory.resolve(name),
        )
        echo(outputDirectory.resolve(name))
    }

    private fun compileWholeProgram(name: String, executable: ProjectConfig.Executable) {
        announce("Compiling $name")
        val options = TargetOptions(profile.emitDebugInfo, executable.positionIndependentExecutable)
        val initializationOrder = sortByInitializationOrder(getAllModulesOf(executable))
        val definitions = modulesByName + compiler.builtinModules.associateBy { it.name }
        val objectFile = outputDirectory.resolve("$name.o")
        compiler.compile(
            CompilationUnit.WholeProgram(initializationOrder.toSet(), executable.module),
            initializationOrder.map(definitions::getValue),
            options,
            objectFile,
        )
        compiler.link(listOf(objectFile), initializationOrder, executable.module, options, outputDirectory.resolve(name))
        echo(outputDirectory.resolve(name))
    }

    private fun announce(activity: String) {
        echo("== $activity")
    }

    private companion object {
        const val MODULES_DIRECTORY_NAME = "modules"
    }
}
