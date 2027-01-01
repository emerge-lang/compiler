package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * The names of functions through which the separately compiled parts of a program are connected. They return void;
 * the main functions carry the C `argc` and `argv`, and module initializers take no parameters.
 */
internal object RuntimeSymbols {
    /**
     * Calls the main function of the program. Only when linking it is known which module provides that function, so
     * that is when this gets defined; it calls the [mainWrapper] of that module. The function that collects stack
     * traces (unwind.em) knows this name, and the one of the wrappers, too.
     */
    const val MAIN = "_emerge_main"

    /**
     * Calls the `main` function of the given module: `_emerge_main_module_<module>`. Defined along with that module, for
     * any module that has such a function, whether it starts the program or not. The function that collects stack
     * traces (unwind.em) knows where this name starts.
     */
    fun mainWrapper(module: CanonicalElementName.Package) = "${MAIN}_module_$module"

    /**
     * Calls the [moduleInitializer]s of all modules in the program. Only when linking it is known which these are, so
     * that is when it gets defined.
     */
    const val INITIALIZE_ALL_MODULES = "_emerge_init_modules"

    /** Initializes all the global variables that are declared in the given module */
    fun moduleInitializer(module: CanonicalElementName.Package) = "_emerge_init_module_$module"
}
