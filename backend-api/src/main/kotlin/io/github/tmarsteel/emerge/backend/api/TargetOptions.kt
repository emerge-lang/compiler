package io.github.tmarsteel.emerge.backend.api

/**
 * What can be chosen when compiling for a target. Not every option makes a difference to every [EmergeBackend].
 */
data class TargetOptions(
    /** whether the executable contains debugging symbols. Matters when compiling, not when linking. */
    val emitDebugInfo: Boolean = false,

    /**
     * Whether the executable can be loaded at any address, which address space layout randomization needs. Matters
     * when linking, not when compiling.
     */
    val positionIndependentExecutable: Boolean = true,
)
