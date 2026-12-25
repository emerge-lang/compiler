package io.github.tmarsteel.emerge.backend.api

import io.github.tmarsteel.emerge.backend.api.ir.IrFunction

/**
 * The program, or more likely the standard library or the platform module, declares intrinsic functions that the
 * backend doesn't know. In contrast to other [CodeGenerationException]s, this is not a bug in the compiler.
 */
class IntrinsicsNotImplementedException(
    val targetName: String,
    val functions: List<IrFunction>,
) : CodeGenerationException(
    functions.joinToString(
        prefix = "The backend for $targetName does not implement these intrinsic functions:\n",
        separator = "\n",
        postfix = "\nIf they are part of the standard library or the platform module, the compiler and its library sources are probably from different versions.",
        transform = { "  ${it.canonicalName} (${it.declaredAt.file.path}:${it.declaredAt.lineNumber})" },
    )
)
