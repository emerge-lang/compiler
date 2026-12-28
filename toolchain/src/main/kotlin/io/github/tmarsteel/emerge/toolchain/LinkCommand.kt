package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.required
import compiler.moduleinterface.ModuleInterface

/**
 * Links what [CompileModuleCommand] has produced for all the modules of a program and for the builtin ones.
 */
class LinkCommand : TargetCommand("link") {
    private val interfaceFiles by option("--module", help = "The .emi file of a module, or of the builtin modules; the .o file has to be next to it. Has to be given for all the modules of the program")
        .interfaceFile()
        .multiple(required = true)
    private val outputDirectory by outputDirectoryOption().required()
    private val executableName by executableNameOption().required()
    private val targetOptionValues by targetOptionsOption()
    override val targetOptions by lazy { parseTargetOptions(targetOptionValues, target) }

    override fun run() {
        checkExecutableName(executableName)
        val objectFiles = interfaceFiles.map {
            it.toAbsolutePath().resolveSibling(it.fileName.toString().removeSuffix(INTERFACE_FILE_EXTENSION) + OBJECT_FILE_EXTENSION)
        }
        checkNoneMissing(interfaceFiles + objectFiles)

        val modules = reportInvalidInterfaces { interfaceFiles.flatMap { ModuleInterface.readModules(it, COMPILER_VERSION) } }
        checkIsComplete(modules)
        link(objectFiles, sortByInitializationOrder(modules), outputDirectory.resolve(executableName))
        echoElapsedTimes()
    }
}
