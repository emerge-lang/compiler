package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * The names of functions through which the separately compiled parts of a program are connected. All of them take no
 * parameters and return void.
 */
internal object RuntimeSymbols {
    /**
     * Wraps the main function of the program. Defined along with the module that has the main function, called by the
     * entrypoint. The function that collects stack traces (unwind.em) knows this name, too.
     */
    const val MAIN = "_emerge_main"

    /**
     * Calls the [moduleInitializer]s of all modules in the program. Only when linking it is known which these are, so
     * that is when it gets defined.
     */
    const val INITIALIZE_ALL_MODULES = "_emerge_init_modules"

    /** Initializes all the global variables that are declared in the given module */
    fun moduleInitializer(module: CanonicalElementName.Package) = "_emerge_init_module_$module"
}
