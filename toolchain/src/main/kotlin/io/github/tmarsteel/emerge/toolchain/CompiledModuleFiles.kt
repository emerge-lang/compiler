package io.github.tmarsteel.emerge.toolchain

import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.nio.file.Path

/**
 * The files that result from compiling a module, or the builtin ones. They are always next to each other.
 */
class CompiledModuleFiles(val interfaceFile: Path) {
    private val baseName = interfaceFile.fileName.toString().removeSuffix(INTERFACE_FILE_EXTENSION)

    val objectFile: Path = interfaceFile.resolveSibling(baseName + OBJECT_FILE_EXTENSION)
    /** see [compiler.moduleinterface.ModuleInterfaceWriter.Result.locationsFile] */
    val locationsFile: Path = interfaceFile.resolveSibling("$baseName$INTERFACE_FILE_EXTENSION-src")

    companion object {
        private const val OBJECT_FILE_EXTENSION = ".o"
        const val INTERFACE_FILE_EXTENSION = ".emi"

        fun ofModule(directory: Path, name: CanonicalElementName.Package) = CompiledModuleFiles(directory.resolve("$name$INTERFACE_FILE_EXTENSION"))
        fun ofBuiltins(directory: Path) = CompiledModuleFiles(directory.resolve("builtins$INTERFACE_FILE_EXTENSION"))
    }
}
