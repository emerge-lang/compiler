package io.github.tmarsteel.emerge.backend.llvm.android

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import java.nio.file.Path

/**
 * What an executable for android gets linked with
 */
data class AndroidRuntimeFiles(
    val crtbeginDynamic: Path,
    val crtendAndroid: Path,
    val libunwind: Path,
    val libc: Path,
    val libdl: Path,
) {
    companion object {
        /**
         * Prefers an NDK that is explicitly configured or named by the environment. Without one, [Termux] has
         * everything that is needed to compile for the device it runs on.
         *
         * @param triple without the API level, e.g. `aarch64-linux-android`
         * @param architecture as clang spells it, e.g. `aarch64`
         */
        fun locate(ndkDirectory: Path?, triple: String, architecture: String, apiLevel: Int): AndroidRuntimeFiles {
            return AndroidNdk.locate(ndkDirectory)?.getRuntimeFiles(triple, architecture, apiLevel)
                ?: Termux.locate(architecture)?.getRuntimeFiles()
                ?: throw CodeGenerationException("Compiling for android needs the android NDK. Set ndk-directory in the toolchain config or the environment variable ANDROID_NDK_HOME to where it is installed.")
        }
    }
}
