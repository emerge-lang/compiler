package io.github.tmarsteel.emerge.toolchain

import java.util.Properties

/**
 * Identifies the source code that this compiler was built from: the git commit. With uncommitted changes, that is not
 * enough, so every build has a version of its own then.
 */
val COMPILER_VERSION: String by lazy {
    val properties = Properties()
    TargetCommand::class.java.getResourceAsStream("/emerge-toolchain-version.properties")!!.use(properties::load)
    determineCompilerVersion(properties::getProperty)
}

internal fun determineCompilerVersion(getProperty: (String) -> String): String {
    val commit = getProperty("commit")
    if (commit.startsWith("$")) {
        // not replaced: not built from a git repository
        return getProperty("version")
    }

    return if (getProperty("hasUncommittedChanges") == "false") commit else "$commit with changes, built ${getProperty("buildTime")}"
}
