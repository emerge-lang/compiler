package io.github.tmarsteel.emerge.toolchain

import com.fasterxml.jackson.databind.JsonMappingException
import com.fasterxml.jackson.databind.exc.UnrecognizedPropertyException
import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.core.ParameterHolder
import com.github.ajalt.clikt.parameters.options.RawOption
import com.github.ajalt.clikt.parameters.options.associate
import com.github.ajalt.clikt.parameters.options.convert
import com.github.ajalt.clikt.parameters.options.help
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.validate
import com.github.ajalt.clikt.parameters.types.path
import compiler.diagnostic.ReportingException
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.toolchain.config.parseModuleName
import io.github.tmarsteel.emerge.toolchain.config.parseOptionsAsConfig

/*
Options that multiple commands have. Paths are absolute, as they are passed on to other programs.
*/

internal fun ParameterHolder.outputDirectoryOption() = option("--output-directory", help = "Where to put the results. Is created if it doesn't exist")
    .path(canBeFile = false)
    .convert { it.toAbsolutePath().normalize() }

internal fun ParameterHolder.executableNameOption() = option("--executable-name", help = "The name of the executable file, in the output directory")

/** see [executableNameOption] */
internal fun checkExecutableName(name: String) {
    if (name.isEmpty() || name == "." || name == ".." || '/' in name || '\\' in name) {
        throw UsageError("The value for --executable-name must be the name of a file, not a path: $name")
    }
}

/** see [parseTargetOptions] */
internal fun ParameterHolder.targetOptionsOption() = option(
    "--target-option",
    metavar = "NAME=VALUE",
    help = "An option for the target, as in the project configuration; e.g. emit-debug-info=true. Can be given multiple times",
).associate()

internal fun RawOption.moduleName() = convert("name") {
    try {
        // the parser stops after the name, without an error if there is more
        parseModuleName(it).takeIf { name -> name.toString() == it } ?: fail("$it is not a valid name for a module")
    } catch (ex: ReportingException) {
        fail("$it is not a valid name for a module: ${ex.diagnostic.message}")
    }
}

/** An interface file; the other files of the module are next to it. Whether it exists has to be checked. */
internal fun RawOption.interfaceFile() = path(canBeDir = false).convert {
    if (!it.fileName.toString().endsWith(TargetCommand.INTERFACE_FILE_EXTENSION)) {
        fail("$it is not a module interface file, their names end with ${TargetCommand.INTERFACE_FILE_EXTENSION}")
    }
    it.toAbsolutePath().normalize()
}

/** @return an instance of [EmergeBackend.projectConfigKClass] */
internal fun parseTargetOptions(options: Map<String, String>, target: EmergeBackend<*, *>): Any {
    val config = try {
        parseOptionsAsConfig(options, target.projectConfigKClass)
    } catch (ex: UnrecognizedPropertyException) {
        val available = ex.knownPropertyIds.map { it.toString() }.filter { it != "output-directory" }.sorted()
        throw UsageError("There is no --target-option ${ex.propertyName}; available: ${available.joinToString()}")
    } catch (ex: JsonMappingException) {
        throw UsageError("Invalid value for --target-option: ${ex.originalMessage}")
    }
    if ("output-directory" in options) {
        throw UsageError("Use --output-directory instead of --target-option output-directory")
    }
    return config
}
