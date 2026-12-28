package io.github.tmarsteel.emerge.backend.api

/**
 * The compiled modules don't make up a complete program. In contrast to other [CodeGenerationException]s, this is
 * not a bug in the compiler.
 */
class LinkingException(message: String, cause: Throwable? = null) : CodeGenerationException(message, cause)
