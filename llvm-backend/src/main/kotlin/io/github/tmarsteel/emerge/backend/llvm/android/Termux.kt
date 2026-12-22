package io.github.tmarsteel.emerge.backend.llvm.android

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import java.nio.file.Path
import kotlin.io.path.Path
import kotlin.io.path.isRegularFile

/**
 * The [termux](https://termux.dev) installation this process runs in
 */
class Termux private constructor(private val prefix: Path) {
    fun getRuntimeFiles() = AndroidRuntimeFiles(
        crtbeginDynamic = getSysrootFile("crtbegin_dynamic.o"),
        crtendAndroid = getSysrootFile("crtend_android.o"),
        libunwind = getSysrootFile("libunwind.a"),
        // termux has no stubs for these, its own compilers link against the ones of the device, too
        libc = getSystemLibrary("libc.so"),
        libdl = getSystemLibrary("libdl.so"),
    )

    private fun getSysrootFile(name: String): Path {
        return prefix.resolve("lib").resolve(name).takeIf { it.isRegularFile() }
            ?: throw CodeGenerationException("Compiling for android in termux needs the package ndk-sysroot, there is no $name in ${prefix.resolve("lib")}. Install it with `pkg install ndk-sysroot`.")
    }

    private fun getSystemLibrary(name: String): Path {
        return SYSTEM_LIBRARY_DIRECTORIES
            .map { it.resolve(name) }
            .firstOrNull { it.isRegularFile() }
            ?: throw CodeGenerationException("Found no $name in ${SYSTEM_LIBRARY_DIRECTORIES.joinToString()}")
    }

    companion object {
        private val DYNAMIC_LINKER = Path("/system/bin/linker64")

        private val SYSTEM_LIBRARY_DIRECTORIES = listOf(
            // only on x86_64 devices that translate arm64 code, such as the emulator; /system/lib64 is for x86_64 there
            Path("/system/lib64/arm64"),
            Path("/system/lib64"),
        )

        /**
         * @param architecture the one to compile for; termux only has the files for that of the device
         * @return `null` if this process doesn't run in termux, or on a different architecture
         */
        fun locate(architecture: String): Termux? {
            val prefix = System.getenv("PREFIX")?.takeUnless { it.isBlank() } ?: return null
            if (System.getProperty("os.arch") != architecture || !DYNAMIC_LINKER.isRegularFile()) {
                return null
            }

            return Termux(Path(prefix))
        }
    }
}
