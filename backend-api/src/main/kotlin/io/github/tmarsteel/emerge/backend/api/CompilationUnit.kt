package io.github.tmarsteel.emerge.backend.api

import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * A set of modules that are compiled together, resulting in one object file.
 */
sealed interface CompilationUnit {
    val modules: Set<CanonicalElementName.Package>

    /**
     * The module whose `main` function starts the program, if the [modules] make up a complete program. Null if they
     * don't: the modules are compiled separately then, and which of them starts the program is decided when linking,
     * see [EmergeBackend.link]. Every module that has a `main` function brings the code to call it.
     */
    val entrypointModule: CanonicalElementName.Package?

    /** The entire program, including the [Builtins] */
    data class WholeProgram(
        override val modules: Set<CanonicalElementName.Package>,
        override val entrypointModule: CanonicalElementName.Package,
    ) : CompilationUnit

    /**
     * The core and std modules and all the modules that come with the backend. They depend on each other, so they
     * cannot be compiled separately.
     */
    data class Builtins(override val modules: Set<CanonicalElementName.Package>) : CompilationUnit {
        override val entrypointModule: CanonicalElementName.Package? = null
    }

    data class SingleModule(val module: CanonicalElementName.Package) : CompilationUnit {
        override val modules = setOf(module)
        override val entrypointModule: CanonicalElementName.Package? = null
    }
}
