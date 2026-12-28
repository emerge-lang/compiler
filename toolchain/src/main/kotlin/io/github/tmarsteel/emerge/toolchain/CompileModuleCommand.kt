package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.parameters.options.flag
import com.github.ajalt.clikt.parameters.options.option
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition

/**
 * Compiles a single module, for [LinkCommand] to put together with the others. All modules that it uses have to be
 * compiled before.
 */
object CompileModuleCommand : TargetCommand() {
    private val moduleName by option("--module", help = "The name of the module to compile, as in the project configuration")
    private val compileBuiltins by option("--builtins", help = "Compile the modules that come with the toolchain: the standard library and the ones specific to the target")
        .flag()

    override fun run() {
        val givenModuleName = moduleName
        if (compileBuiltins == (givenModuleName != null)) {
            throw UsageError("Give either --module or --builtins")
        }

        if (givenModuleName == null) {
            compile(builtinsUnit, sortByDependency(emptyList()), writeInterface = true)
        } else {
            if (builtinModules.any { it.name.toString() == givenModuleName }) {
                throw UsageError("$givenModuleName comes with the toolchain; these modules can only be compiled together, using --builtins")
            }
            val module = projectModules.find { it.name.toString() == givenModuleName }
                ?: throw UsageError("There is no module $givenModuleName in the project configuration")
            compile(
                CompilationUnit.SingleModule(module.name),
                listOf(module),
                compiledDependencies = listOf(builtinsUnit) + module.transitiveDependencies().map { CompilationUnit.SingleModule(it.name) },
                writeInterface = true,
            )
        }
        echoElapsedTimes()
    }

    private fun ConfigModuleDefinition.transitiveDependencies(): Set<ConfigModuleDefinition> {
        // reports circular dependencies
        sortByDependency(projectModules)

        val dependencies = LinkedHashSet<ConfigModuleDefinition>()
        fun addDependenciesOf(module: ConfigModuleDefinition) {
            projectModules
                .filter { it.name in module.uses }
                .filter(dependencies::add)
                .forEach(::addDependenciesOf)
        }
        addDependenciesOf(this)
        return dependencies
    }
}
