package io.github.tmarsteel.emerge.integrationtests

import java.nio.file.Path
import java.nio.file.Paths
import java.util.concurrent.TimeUnit
import kotlin.io.path.copyTo
import kotlin.io.path.exists
import kotlin.io.path.isRegularFile

/**
 * The built toolchain to test, and how to run what it produces for [target] on this machine.
 */
class TestEnvironment private constructor(
    val programsDirectory: Path,
    val workDirectory: Path,
    val javaExecutable: Path,
    val toolchainJar: Path,
    val toolchainConfig: Path,
    /** the target to compile for: the one whose binaries this machine can run, so that they can be tested */
    val target: String,
    val executor: Executor,
) {
    /** whether the target can load executables at a fixed address */
    val supportsFixedAddressExecutables: Boolean get() = target != ANDROID_TARGET

    /**
     * How many programs to compile and run at the same time. The compiler keeps about two processors busy. All programs
     * are put into the same place on an android device, so there it is one at a time.
     */
    val parallelism: Int get() = if (executor == Executor.ADB) 1 else (Runtime.getRuntime().availableProcessors() / 2).coerceIn(1, 4)

    /** How to run a binary for [target] from this machine */
    enum class Executor {
        NATIVE {
            override fun commandFor(binary: Path, arguments: List<String>, environment: Map<String, String>) =
                listOf(binary.toAbsolutePath().toString()) + arguments
        },
        WSL {
            // wsl.exe translates the working directory of the process, so the path is given relative to that.
            // Custom variables are passed through env because Windows does not propagate them into WSL by itself.
            override fun commandFor(binary: Path, arguments: List<String>, environment: Map<String, String>) =
                listOf("wsl.exe", "-e") + withEnvironment(
                    listOf("./" + binary.fileName.toString()) + arguments,
                    environment,
                )
        },
        /** on the android device or emulator that adb is connected to; if there are more, set ANDROID_SERIAL */
        ADB {
            override fun preparationsFor(binary: Path) = listOf(
                listOf(adbExecutable, "shell", "rm -rf $DEVICE_DIRECTORY && mkdir -p $DEVICE_DIRECTORY"),
                listOf(adbExecutable, "push", binary.toAbsolutePath().toString(), "$DEVICE_DIRECTORY/runnable"),
            )

            override fun commandFor(binary: Path, arguments: List<String>, environment: Map<String, String>): List<String> {
                val environmentPrefix = if (environment.isEmpty()) {
                    ""
                } else {
                    "env " + environment.entries.joinToString(" ") { shellQuote("${it.key}=${it.value}") } + " "
                }
                val argumentsSuffix = arguments.joinToString("") { " " + shellQuote(it) }
                return listOf(
                    adbExecutable,
                    "shell",
                    "cd $DEVICE_DIRECTORY && chmod 755 runnable && ${environmentPrefix}./runnable$argumentsSuffix",
                )
            }
        },
        ;

        /** commands that have to succeed before the one from [commandFor] */
        open fun preparationsFor(binary: Path): List<List<String>> = emptyList()

        abstract fun commandFor(binary: Path, arguments: List<String>, environment: Map<String, String>): List<String>

        protected fun withEnvironment(command: List<String>, environment: Map<String, String>): List<String> {
            if (environment.isEmpty()) return command
            return listOf("env") + environment.entries.map { "${it.key}=${it.value}" } + command
        }

        protected fun shellQuote(value: String): String = buildString {
            append('"')
            value.forEach { character ->
                when (character) {
                    '\\', '"', '$', '`' -> append('\\').append(character)
                    else -> append(character)
                }
            }
            append('"')
        }

        /** whether binaries can be run in valgrind at all; if so, it has to be installed, see [hasValgrind] */
        val supportsValgrind: Boolean get() = this != ADB

        /**
         * Runs [binary] in valgrind, which exits with [exitCodeOnError] if it finds an error or a block that is
         * definitely lost.
         * @param suppressions will be copied next to the [binary], for the same reason the path of that is relative with [WSL]
         */
        fun valgrindCommandFor(
            binary: Path,
            suppressions: Path,
            exitCodeOnError: Int,
            arguments: List<String>,
            environment: Map<String, String>,
        ): List<String> {
            suppressions.copyTo(binary.resolveSibling(suppressions.fileName), overwrite = true)
            val valgrind = listOf(
                "valgrind",
                "--quiet",
                "--leak-check=full",
                "--show-leak-kinds=definite",
                "--errors-for-leak-kinds=definite",
                "--num-callers=20",
                "--suppressions=./${suppressions.fileName}",
                "--error-exitcode=$exitCodeOnError",
                "./" + binary.fileName.toString(),
            ) + arguments
            return when (this) {
                NATIVE -> valgrind
                WSL -> listOf("wsl.exe", "-e") + withEnvironment(valgrind, environment)
                ADB -> throw UnsupportedOperationException("there is no valgrind on android devices")
            }
        }

        val hasValgrind: Boolean by lazy {
            if (this == WSL) succeeds("wsl.exe", "-e", "valgrind", "--version") else succeeds("valgrind", "--version")
        }
    }

    sealed interface Detection {
        class Available(val environment: TestEnvironment) : Detection
        class Unavailable(val reason: String) : Detection
    }

    companion object {
        const val PROPERTY_TOOLCHAIN_DIR = "emerge.integration-tests.toolchain-dir"
        const val PROPERTY_OPTIONAL = "emerge.integration-tests.optional"
        /** the target to compile for; by default the one that matches this machine */
        const val PROPERTY_TARGET = "emerge.integration-tests.target"

        private const val ANDROID_TARGET = "aarch64-linux-android"
        /** one of the few places on the device that the shell user may run executables from */
        private const val DEVICE_DIRECTORY = "/data/local/tmp/emerge-integration-tests"

        private val adbExecutable: String by lazy {
            listOf("ANDROID_HOME", "ANDROID_SDK_ROOT")
                .mapNotNull { System.getenv(it)?.takeUnless { path -> path.isBlank() } }
                .flatMap { listOf("adb", "adb.exe").map { name -> Path.of(it, "platform-tools", name) } }
                .firstOrNull { it.isRegularFile() }
                ?.toString()
                ?: "adb"
        }

        /** if true, an environment that cannot run the tests is a reason to skip them rather than a failure */
        val isOptional: Boolean get() = System.getProperty(PROPERTY_OPTIONAL).toBoolean()

        fun detect(): Detection {
            val repositoryRoot = requiredPath("emerge.integration-tests.repository-root")
            val programsDirectory = requiredPath("emerge.integration-tests.programs")
            val workDirectory = requiredPath("emerge.integration-tests.work-directory")
            val currentJava = Path.of(System.getProperty("java.home"), "bin", "java")

            val toolchainDirectory = System.getProperty(PROPERTY_TOOLCHAIN_DIR)
                ?.takeUnless { it.isBlank() }
                ?.let { Paths.get(it).toAbsolutePath().normalize() }

            val javaExecutable: Path
            val toolchainJar: Path
            val toolchainConfig: Path
            val howToFix: String
            if (toolchainDirectory != null) {
                // an installed toolchain, laid out like the distributable archives
                toolchainJar = toolchainDirectory.resolve("bin").resolve("toolchain.jar")
                toolchainConfig = toolchainDirectory.resolve("toolchain-config.yml")
                javaExecutable = sequenceOf("java", "java.exe")
                    .map { toolchainDirectory.resolve("jre").resolve("bin").resolve(it) }
                    .firstOrNull { it.isRegularFile() }
                    ?: currentJava
                howToFix = "$PROPERTY_TOOLCHAIN_DIR must point to an installed toolchain"
            } else {
                // the toolchain as built in this working copy
                toolchainJar = repositoryRoot.resolve("toolchain").resolve("target").resolve("toolchain.jar")
                toolchainConfig = repositoryRoot.resolve("toolchain-config.yml")
                javaExecutable = currentJava
                howToFix = "build the toolchain module and create the configuration from toolchain-config.yml.dist, or set $PROPERTY_TOOLCHAIN_DIR to an installed toolchain"
            }

            for (file in listOf(toolchainJar, toolchainConfig)) {
                if (!file.exists()) {
                    return Detection.Unavailable("$file does not exist; $howToFix")
                }
            }

            val target: String
            val executor: Executor
            if (System.getProperty(PROPERTY_TARGET) == ANDROID_TARGET) {
                target = ANDROID_TARGET
                if (!succeeds(adbExecutable, "shell", "true")) {
                    return Detection.Unavailable("found no way to run an android binary: `$adbExecutable shell` doesn't work. Connect a device or start an emulator that runs arm64 binaries; if there is more than one, set ANDROID_SERIAL")
                }
                executor = Executor.ADB
            } else {
                val architecture = System.getProperty("os.arch").lowercase()
                target = TARGET_BY_ARCHITECTURE[architecture]
                    ?: return Detection.Unavailable("the compiler has no backend for this machines architecture ($architecture); it compiles for ${TARGET_BY_ARCHITECTURE.values.joinToString()}")

                val requestedTarget = System.getProperty(PROPERTY_TARGET)?.takeUnless { it.isBlank() }
                if (requestedTarget != null && requestedTarget != target) {
                    return Detection.Unavailable("binaries for $requestedTarget don't run on this machine; it can run $target, and $ANDROID_TARGET through adb")
                }

                executor = detectLinuxExecutor()
                    ?: return Detection.Unavailable("found no way to run a linux binary: this is neither linux nor a windows with a usable wsl.exe")
            }

            return Detection.Available(TestEnvironment(
                programsDirectory,
                workDirectory,
                javaExecutable,
                toolchainJar,
                toolchainConfig,
                target,
                executor,
            ))
        }

        private fun requiredPath(property: String): Path {
            val value = System.getProperty(property) ?: error("Missing system property $property; it is set in the pom.xml")
            return Paths.get(value).toAbsolutePath().normalize()
        }

        /**
         * The target to compile for, by the architecture of the machine running the tests. The programs have to
         * run to be tested, so this is always the architecture at hand; on windows that is the architecture of
         * WSL, which matches the host.
         */
        private val TARGET_BY_ARCHITECTURE = mapOf(
            "amd64" to "x86_64-pc-linux-gnu",
            "x86_64" to "x86_64-pc-linux-gnu",
            "aarch64" to "aarch64-unknown-linux-gnu",
            "arm64" to "aarch64-unknown-linux-gnu",
        )

        private fun detectLinuxExecutor(): Executor? {
            val osName = System.getProperty("os.name").lowercase()
            return when {
                "linux" in osName -> Executor.NATIVE
                "windows" in osName && succeeds("wsl.exe", "-e", "true") -> Executor.WSL
                else -> null
            }
        }

        private fun succeeds(vararg command: String): Boolean {
            return try {
                val process = ProcessBuilder(*command)
                    .redirectErrorStream(true)
                    .redirectOutput(ProcessBuilder.Redirect.DISCARD)
                    .start()
                if (process.waitFor(60, TimeUnit.SECONDS)) {
                    process.exitValue() == 0
                } else {
                    process.destroyForcibly()
                    false
                }
            } catch (_: java.io.IOException) {
                false
            }
        }
    }
}
