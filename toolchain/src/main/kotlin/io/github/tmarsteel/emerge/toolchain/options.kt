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
import io.github.tmarsteel.emerge.backend.api.TargetOptions
import io.github.tmarsteel.emerge.toolchain.config.InvalidModuleNameException
import io.github.tmarsteel.emerge.toolchain.config.parseModuleName
import io.github.tmarsteel.emerge.toolchain.config.parseOptionsAsConfig

/*
Options that multiple commands have.
*/

internal fun ParameterHolder.outputDirectoryOption() = option("--output-directory", help = "Where to put the results. Is created if it doesn't exist")
    .path(canBeFile = false)
    .convert { it.toAbsolutePath().normalize() }

internal fun ParameterHolder.executableNameOption() = option("--executable-name", help = "The name of the executable file, in the output directory")

/** see [executableNameOption] */
internal fun isFileName(name: String): Boolean = name.isNotEmpty() && name != "." && name != ".." && '/' !in name && '\\' !in name

/** see [parseTargetOptions] */
internal fun ParameterHolder.targetOptionsOption() = option(
    "--target-option",
    metavar = "NAME=VALUE",
    help = "An option for the target, e.g. emit-debug-info=true. Can be given multiple times",
).associate()

internal fun RawOption.moduleName() = convert("name") {
    try {
        parseModuleName(it)
    } catch (ex: InvalidModuleNameException) {
        fail(ex.message!!)
    }
}

/**
 * An interface file; the other files of the module are next to it. Whether it exists has to be checked. The path is as
 * given, so that it can be reported back that way.
 */
internal fun RawOption.interfaceFile() = path(canBeDir = false).convert {
    if (!it.fileName.toString().endsWith(CompiledModuleFiles.INTERFACE_FILE_EXTENSION)) {
        fail("$it is not a module interface file, their names end with ${CompiledModuleFiles.INTERFACE_FILE_EXTENSION}")
    }
    it
}

internal fun parseTargetOptions(options: Map<String, String>): TargetOptions = try {
    parseOptionsAsConfig(options, TargetOptions::class)
} catch (ex: UnrecognizedPropertyException) {
    throw UsageError("There is no --target-option ${ex.propertyName}; available: ${ex.knownPropertyIds.map { it.toString() }.sorted().joinToString()}")
} catch (ex: JsonMappingException) {
    throw UsageError("Invalid value for --target-option: ${ex.originalMessage}")
}
