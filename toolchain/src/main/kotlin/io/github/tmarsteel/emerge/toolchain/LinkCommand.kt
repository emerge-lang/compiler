package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.required
import compiler.moduleinterface.ModuleInterface

/**
 * Links what [CompileModuleCommand] has produced for all the modules of a program and for the builtin ones.
 */
class LinkCommand : TargetCommand(
    "link",
    help = "Builds an executable from the results of compile-module, for build tools.",
) {
    private val interfaceFiles by option("--module", help = "The .emi file of a module, or of the builtin modules; the .o file has to be next to it. Has to be given for all the modules of the program")
        .interfaceFile()
        .multiple(required = true)
    private val outputDirectory by outputDirectoryOption().required()
    private val executableName by executableNameOption().required()
    private val entrypointModule by option("--entrypoint-module", help = "The module whose main function starts the program. Without it, exactly one of the modules must have a main function")
        .moduleName()
    private val targetOptionValues by targetOptionsOption()

    override fun runForTarget() {
        if (!isFileName(executableName)) {
            throw UsageError("The value for --executable-name must be the name of a file, not a path: $executableName")
        }
        val objectFiles = interfaceFiles.map { CompiledModuleFiles(it.toAbsolutePath()).objectFile }
        compiler.checkNoneMissing(interfaceFiles + objectFiles)

        val modules = compiler.reportInvalidInterfaces { interfaceFiles.flatMap { ModuleInterface.readModules(it, COMPILER_VERSION) } }
        compiler.checkIsComplete(modules)
        compiler.link(
            objectFiles,
            compiler.sortByInitializationOrder(modules),
            compiler.determineEntrypoint(modules, entrypointModule),
            parseTargetOptions(targetOptionValues),
            outputDirectory.resolve(executableName),
        )
        compiler.echoElapsedTimes()
    }
}
