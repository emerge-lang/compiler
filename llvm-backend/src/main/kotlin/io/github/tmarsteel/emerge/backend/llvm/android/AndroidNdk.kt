package io.github.tmarsteel.emerge.backend.llvm.android

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import java.nio.file.Path
import kotlin.io.path.Path
import kotlin.io.path.isDirectory
import kotlin.io.path.isRegularFile
import kotlin.io.path.listDirectoryEntries

/**
 * Finds the files to link against in an installation of the android NDK
 */
class AndroidNdk(val directory: Path) {
    // there is one directory per host the NDK runs on, and an installation has only one
    private val prebuiltDirectory: Path = directory.resolve("toolchains/llvm/prebuilt")
        .subdirectories()
        .firstOrNull { it.resolve("sysroot").isDirectory() }
        ?: throw CodeGenerationException("$directory is not an android NDK: found no toolchains/llvm/prebuilt/<host>/sysroot in it")

    /**
     * @param triple without the API level, e.g. `aarch64-linux-android`
     * @param name e.g. `libc.so`
     */
    fun getSysrootLibrary(triple: String, apiLevel: Int, name: String): Path {
        return prebuiltDirectory.resolve("sysroot/usr/lib/$triple/$apiLevel/$name").requireInNdk()
    }

    /**
     * @param architecture as clang spells it, e.g. `aarch64`
     */
    fun getLibunwind(architecture: String): Path {
        // the directory has the version of clang in its name; older NDKs have it in lib64
        val candidates = listOf("lib", "lib64")
            .flatMap { prebuiltDirectory.resolve(it).resolve("clang").subdirectories() }
            .map { it.resolve("lib/linux/$architecture/libunwind.a") }

        return candidates.firstOrNull { it.isRegularFile() }
            ?: throw CodeGenerationException("The android NDK in $directory has no libunwind.a for $architecture")
    }

    private fun Path.requireInNdk(): Path {
        if (!isRegularFile()) {
            throw CodeGenerationException("The android NDK in $directory has no ${directory.relativize(this)}")
        }
        return this
    }

    companion object {
        private val ENVIRONMENT_VARIABLES = listOf("ANDROID_NDK_HOME", "ANDROID_NDK_ROOT")

        /**
         * @param configuredDirectory takes precedence over the environment variables that android tools commonly use
         */
        fun locate(configuredDirectory: Path?): AndroidNdk {
            val directory = configuredDirectory
                ?: ENVIRONMENT_VARIABLES.firstNotNullOfOrNull { name -> System.getenv(name)?.takeUnless { it.isBlank() } }?.let(::Path)
                ?: throw CodeGenerationException("Compiling for android needs the android NDK. Set ndk-directory in the toolchain config or the environment variable ${ENVIRONMENT_VARIABLES.first()} to where it is installed.")

            return AndroidNdk(directory.toAbsolutePath())
        }

        private fun Path.subdirectories(): List<Path> {
            return if (isDirectory()) listDirectoryEntries().filter { it.isDirectory() }.sorted() else emptyList()
        }
    }
}
