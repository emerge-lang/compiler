package io.github.tmarsteel.emerge.toolchain

import compiler.InternalCompilerError
import io.github.tmarsteel.emerge.backend.api.CompilationUnit

/**
 * Compiles and links the entire program.
 */
object CompileCommand : TargetCommand() {
    override fun run() {
        val modules = sortByDependency(projectModules)
        val unit = CompilationUnit.WholeProgram(modules.map { it.name }.toSet())
        compile(unit, modules)
        link(listOf(unit), modules)
        echoElapsedTimes()
    }
}

fun main(args: Array<String>) {
    if (backends.isEmpty()) {
        throw InternalCompilerError("No backends found!")
    }
    CompileCommand.main(args)
}
