package io.github.tmarsteel.emerge.backend.llvm.linux

import kotlin.io.path.Path
import kotlin.io.path.isRegularFile

/** What the compiler is running on */
internal object HostMachine {
    /** as in LLVM target triples */
    val architecture: String = when (val name = System.getProperty("os.arch").lowercase()) {
        "amd64" -> "x86_64"
        "arm64" -> "aarch64"
        else -> name
    }

    /** the JVM calls android linux, too */
    val isAndroid: Boolean by lazy { isLinuxKernel && Path("/system/bin/linker64").isRegularFile() }

    /** linux with anything but the C library of android */
    val isLinux: Boolean get() = isLinuxKernel && !isAndroid

    private val isLinuxKernel = "linux" in System.getProperty("os.name").lowercase()
}
