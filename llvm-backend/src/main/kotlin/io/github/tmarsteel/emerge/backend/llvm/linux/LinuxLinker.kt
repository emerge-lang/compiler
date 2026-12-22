package io.github.tmarsteel.emerge.backend.llvm.linux

import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.ToolDiscoverer
import io.github.tmarsteel.emerge.backend.llvm.runSyncCapturing
import java.nio.file.Path

class LinuxLinker(val linkerBinary: Path) {
    fun linkObjectFilesToELF(
        objectFiles: List<Path>,
        outputFile: Path,
        /** whether the executable can be loaded at any address, or only at the one chosen by the linker */
        positionIndependentExecutable: Boolean,
        dynamicallyLinkAtRuntime: List<String> = emptyList(),
        runtimeDynamicLinker: UnixPath = UnixPath("/usr/lib64/ld-linux-x86-64.so.2"),
        libraryPaths: List<Path> = emptyList(),
        /**
         * Shared objects to take symbols from, each recorded as a dependency only if something actually needs it -
         * the same deal as the `AS_NEEDED` in the linker script that a libc installation calls `libc.so`.
         */
        asNeededSharedObjects: List<Path> = emptyList(),
    ) {
        val command = mutableListOf(
            linkerBinary.toString(),
            "-o", outputFile.toString(),
            "--dynamic-linker=${runtimeDynamicLinker.path}",
            // always explicit, linkers differ in their default
            if (positionIndependentExecutable) "-pie" else "-no-pie",
            // the index that unwinders find the .eh_frame of a loaded ELF file with
            "--eh-frame-hdr",
        )

        libraryPaths.forEach {
            command += "--library-path"
            command += it.toString()
        }
        dynamicallyLinkAtRuntime.forEach {
            command += "--library"
            command += it
        }

        objectFiles.forEach {
            command += it.toString()
        }
        if (asNeededSharedObjects.isNotEmpty()) {
            command += "--as-needed"
            asNeededSharedObjects.forEach {
                command += it.toString()
            }
        }

        val result = runSyncCapturing(command)
        if (result.exitCode == 0) {
            return
        }

        throw LinuxLinkerException(
            "linker failed; command: $command\nerror:\n" + result.standardErrorAsString(),
            result.exitCode,
        )
    }

    companion object {
        /**
         * Looks for a linker that can link ELF files on any host, in this order:
         * 1. `ld.lld` of the given LLVM installation
         * 2. `ld.lld` of an lld installed next to it, as homebrew does (`llvm@20` and `lld@20`)
         * 3. `ld.lld-20` and `ld.lld` on the path
         * 4. `ld` on the path, which only does where it is that of a linux system
         */
        fun fromLlvmInstallationDirectory(llvmInstallationDirectory: Path): LinuxLinker {
            val candidates = mutableListOf(
                llvmInstallationDirectory.resolve("bin").resolve("ld.lld").toString(),
            )
            val llvmDirectoryName = llvmInstallationDirectory.fileName?.toString()
            if (llvmDirectoryName != null && llvmDirectoryName.startsWith("llvm")) {
                candidates += llvmInstallationDirectory
                    .resolveSibling("lld" + llvmDirectoryName.removePrefix("llvm"))
                    .resolve("bin")
                    .resolve("ld.lld")
                    .toString()
            }
            candidates += "ld.lld-20"
            candidates += "ld.lld"
            candidates += "ld"

            return LinuxLinker(ToolDiscoverer.INSTANCE.discover(*candidates.toTypedArray()))
        }
    }
}

class LinuxLinkerException(message: String, val exitCode: Int) : CodeGenerationException(message)

/**
 * Some type-safety for unix paths, because [java.nio.file.Path] can't be used reliably; unix-specific
 * implementations are private to the JVM.
 */
data class UnixPath(val path: String)