package io.github.tmarsteel.emerge.toolchain

import io.github.tmarsteel.emerge.backend.api.CompilationUnit

/**
 * Links what [CompileModuleCommand] has produced for all the modules of the project and for the builtin ones.
 */
object LinkCommand : TargetCommand() {
    override fun run() {
        val units = listOf(CompilationUnit.Builtins(builtinModules.map { it.name }.toSet())) +
            projectModules.map { CompilationUnit.SingleModule(it.name) }
        link(units, sortByDependency(projectModules))
        echoElapsedTimes()
    }
}
