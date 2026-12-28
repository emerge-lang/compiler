package io.github.tmarsteel.emerge.backend.api

import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * A set of modules that are compiled together, resulting in one object file.
 */
sealed interface CompilationUnit {
    val modules: Set<CanonicalElementName.Package>

    /** The entire program, including the [Builtins] */
    data class WholeProgram(override val modules: Set<CanonicalElementName.Package>) : CompilationUnit

    /**
     * The core and std modules and all the modules that come with the backend. They depend on each other, so they
     * cannot be compiled separately.
     */
    data class Builtins(override val modules: Set<CanonicalElementName.Package>) : CompilationUnit

    data class SingleModule(val module: CanonicalElementName.Package) : CompilationUnit {
        override val modules = setOf(module)
    }
}
