package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.core.requireObject
import com.github.ajalt.clikt.parameters.options.default
import compiler.InternalCompilerError
import compiler.moduleinterface.ModuleInterface
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.toolchain.config.ProjectConfig

/**
 * Compiles and links the entire program.
 */
class CompileCommand : TargetCommand("compile") {
    private val projectConfig by requireObject<ProjectConfig>()
    private val givenOutputDirectory by outputDirectoryOption()
    private val executableName by executableNameOption().default("runnable")
    override val targetOptions: Any get() = projectConfig.targets[target]
        ?: throw UsageError("Target ${target.targetName} is not configured for the project")

    override fun run() {
        checkExecutableName(executableName)
        @Suppress("UNCHECKED_CAST")
        val outputDirectory = givenOutputDirectory
            ?: (target as EmergeBackend<*, in Any>).getOutputDirectory(targetOptions)?.toAbsolutePath()
            ?: throw CliktError("There is no output directory, neither in the project configuration nor as --output-directory")

        val modules = builtinModules + projectConfig.modules
        val initializationOrder = sortByInitializationOrder(modules.map { ModuleInterface.Module(it.name, it.uses) })
        val objectFile = outputDirectory.resolve("out$OBJECT_FILE_EXTENSION")
        compile(
            CompilationUnit.WholeProgram(modules.map { it.name }.toSet()),
            modules.sortedBy { initializationOrder.indexOf(it.name) },
            objectFile,
        )
        link(listOf(objectFile), initializationOrder, outputDirectory.resolve(executableName))
        echoElapsedTimes()
    }
}

fun main(args: Array<String>) {
    if (backends.isEmpty()) {
        throw InternalCompilerError("No backends found!")
    }
    CompileCommand().main(args)
}
