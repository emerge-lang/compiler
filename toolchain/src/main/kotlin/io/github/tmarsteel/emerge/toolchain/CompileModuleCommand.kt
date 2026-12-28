package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.parameters.options.flag
import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.required
import com.github.ajalt.clikt.parameters.types.path
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import kotlin.io.path.invariantSeparatorsPathString
import kotlin.io.path.writeLines

/**
 * Compiles a single module, for [LinkCommand] to put together with the others. All modules that it uses have to be
 * compiled before.
 *
 * Everything this depends on is in the arguments, so that build tools know when it has to be done again.
 */
class CompileModuleCommand : TargetCommand(
    "compile-module",
    help = "Compiles a single module, for build tools. All the modules that it uses have to be compiled before.",
) {
    private val compileBuiltins by option("--builtins", help = "Compile the modules that come with the toolchain: the standard library and the ones specific to the target")
        .flag()
    private val moduleName by option("--module", help = "The name of the module to compile").moduleName()
    private val sourceDirectory by option("--sources", help = "The directory with the source code of the module. This path ends up in the results as given, e.g. in debug info; so with a relative path, these are the same on all machines")
        .path(mustExist = true, canBeFile = false)
    private val uses by option("--uses", help = "The name of a module that the source code can access. Can be given multiple times")
        .moduleName()
        .multiple()
    private val dependencies by option("--dependency", help = "The .emi file of a module that this one uses, directly or indirectly; or of the builtin modules. Can be given multiple times")
        .interfaceFile()
        .multiple()
    private val unusedInputsFile by option("--unused-inputs-list", help = "Where to write the paths of the .emi-src files that had no influence on the results, one per line. As long as all other inputs stay the same, a change to these doesn't require compiling again")
        .path(canBeDir = false)
    private val outputDirectory by outputDirectoryOption().required()
    private val targetOptionValues by targetOptionsOption()
    private val targetOptions by lazy { parseTargetOptions(targetOptionValues) }

    override fun runForTarget() {
        val name = moduleName
        if (compileBuiltins == (name != null)) {
            throw UsageError("Give either --module or --builtins")
        }

        if (name == null) {
            compileBuiltins()
        } else {
            compileModule(ConfigModuleDefinition(
                name,
                sourceDirectory ?: throw UsageError("--sources is missing for the module $name"),
                uses.toSet(),
            ))
        }
        compiler.echoElapsedTimes()
    }

    private fun compileBuiltins() {
        if (sourceDirectory != null || uses.isNotEmpty() || dependencies.isNotEmpty() || unusedInputsFile != null) {
            throw UsageError("--sources, --uses, --dependency and --unused-inputs-list have no meaning for --builtins")
        }

        val files = CompiledModuleFiles.ofBuiltins(outputDirectory)
        compiler.compile(compiler.builtinsUnit, compiler.builtinModules, targetOptions, files.objectFile, interfaceFiles = files)
    }

    private fun compileModule(module: ConfigModuleDefinition) {
        if (module.name in compiler.builtinsUnit.modules) {
            throw UsageError("${module.name} comes with the toolchain; these modules can only be compiled together, using --builtins")
        }
        val files = CompiledModuleFiles.ofModule(outputDirectory, module.name)
        if (dependencies.any { it.toAbsolutePath().normalize() == files.interfaceFile }) {
            throw UsageError("${files.interfaceFile} is the result, it cannot be a --dependency, too")
        }
        if (dependencies.isEmpty()) {
            // reports that at least the builtins are needed
            compiler.checkIsComplete(emptyList())
        }

        val unusedFiles = compiler.compile(
            CompilationUnit.SingleModule(module.name),
            listOf(module),
            targetOptions,
            files.objectFile,
            dependencies = dependencies.map(::CompiledModuleFiles),
            interfaceFiles = files,
        )
        // the format of unused_inputs_list in bazel
        unusedInputsFile?.writeLines(unusedFiles.map { it.invariantSeparatorsPathString })
    }
}
