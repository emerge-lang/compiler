package io.github.tmarsteel.emerge.integrationtests

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import kotlin.io.path.copyTo
import kotlin.io.path.createDirectories
import kotlin.io.path.exists
import kotlin.io.path.isDirectory
import kotlin.io.path.name
import kotlin.io.path.readText
import kotlin.io.path.writeText

/**
 * One directory below `programs`: the module `<name>` with its sources in `src`, and what running it must result in.
 */
class EmergeProgram(val directory: Path) {
    val name: String = directory.name
    val sourceDirectory: Path = directory.resolve("src")
    val expectedStdout: String get() = directory.resolve(EXPECTED_STDOUT_FILE).readText().normalizeLineEndings()
    val expectedExitCode: Int get() = directory.resolve(EXPECTED_EXIT_CODE_FILE)
        .takeIf { it.exists() }
        ?.readText()?.trim()?.toInt()
        ?: 0
    /** whether to run the program in valgrind, too */
    val isCheckedWithValgrind: Boolean get() = directory.resolve(VALGRIND_FILE).exists()

    class ProcessResult(val exitCode: Int, val stdout: String, val stderr: String)

    /** the module that is named like the program, and the ones in [MODULES_DIRECTORY] */
    val modules: List<Module> by lazy {
        val furtherModules = directory.resolve(MODULES_DIRECTORY)
            .takeIf { it.isDirectory() }
            ?.let { modulesDirectory ->
                Files.list(modulesDirectory).use { entries -> entries.toList() }
                    .sortedBy { it.name }
                    .map { moduleDirectory ->
                        val usesFile = moduleDirectory.resolve(USES_FILE)
                        val uses = if (usesFile.exists()) usesFile.readText().lines().map { it.trim() }.filter { it.isNotEmpty() } else emptyList()
                        Module(moduleDirectory.name, moduleDirectory.resolve("src"), uses)
                    }
            }
            ?: emptyList()

        listOf(Module(name, sourceDirectory, furtherModules.map { it.name })) + furtherModules
    }

    class Module(val name: String, val sourceDirectory: Path, val uses: List<String>)

    /**
     * Runs the built toolchain the way a user does.
     */
    class Build(
        private val environment: TestEnvironment,
        name: String,
        val modules: List<Module>,
        /** the value for the option in the project config; `null` to leave it out */
        positionIndependentExecutable: Boolean? = null,
    ) {
        private val workDirectory = environment.workDirectory.resolve(name)
        val outputDirectory: Path = workDirectory.resolve("out")
        val binary: Path = outputDirectory.resolve("runnable")
        private val projectConfig = workDirectory.resolve("emerge-build.yml")

        init {
            outputDirectory.toFile().deleteRecursively()
            outputDirectory.createDirectories()

            projectConfig.writeText(buildString {
                appendLine(if (modules.isEmpty()) "modules: []" else "modules:")
                for (module in modules) {
                    appendLine("  - name: ${module.name}")
                    appendLine("    sources: ${module.sourceDirectory.yamlString()}")
                    appendLine("    uses: [${module.uses.joinToString()}]")
                }
                appendLine("targets:")
                appendLine("  ${environment.target}:")
                appendLine("    output-directory: ${outputDirectory.yamlString()}")
                if (positionIndependentExecutable != null) {
                    appendLine("    position-independent-executable: $positionIndependentExecutable")
                }
            })
        }

        /** each one after all that it uses */
        val modulesInDependencyOrder: List<Module> get() {
            val inOrder = LinkedHashSet<Module>()
            fun add(module: Module) {
                modules.filter { it.name in module.uses }.forEach(::add)
                inOrder.add(module)
            }
            modules.forEach(::add)
            return inOrder.toList()
        }

        fun compile(): ProcessResult = runToolchain("compile")
        fun compileModule(name: String): ProcessResult = runToolchain("compile-module", "--module", name)
        fun compileBuiltins(): ProcessResult = runToolchain("compile-module", "--builtins")
        fun link(): ProcessResult = runToolchain("link")

        fun runToolchain(command: String, vararg arguments: String): ProcessResult = run(
            listOf(
                environment.javaExecutable.toString(),
                "-jar", environment.toolchainJar.toString(),
                "--toolchain-config", environment.toolchainConfig.toString(),
                "project",
                "--project-config", projectConfig.toString(),
                command,
                "--target", environment.target,
                *arguments,
            ),
            workDirectory,
            COMPILE_TIMEOUT_SECONDS,
        )

        /** in place of [compileBuiltins], as that gives the same result for all programs */
        fun useBuiltinsOf(other: Build) {
            for (extension in listOf("o", "emi", "emi-src")) {
                val file = outputDirectory.resolve("modules").resolve("$BUILTINS.$extension")
                file.parent.createDirectories()
                other.outputDirectory.resolve("modules").resolve(file.name).copyTo(file, overwrite = true)
            }
        }
    }

    fun execute(environment: TestEnvironment, binary: Path): ProcessResult {
        for (command in environment.executor.preparationsFor(binary)) {
            val result = run(command, binary.parent, RUN_TIMEOUT_SECONDS)
            if (result.exitCode != 0) {
                throw AssertionError("`${command.joinToString(" ")}` failed (exit code ${result.exitCode}):\n${result.stdout}\n${result.stderr}")
            }
        }

        return run(environment.executor.commandFor(binary), binary.parent, RUN_TIMEOUT_SECONDS)
    }

    /** the exit code of the result is [VALGRIND_ERROR_EXIT_CODE] if valgrind found something, and the report is in stderr */
    fun executeInValgrind(environment: TestEnvironment, binary: Path): ProcessResult {
        val command = environment.executor.valgrindCommandFor(
            binary,
            environment.programsDirectory.resolve(VALGRIND_SUPPRESSIONS_FILE),
            VALGRIND_ERROR_EXIT_CODE,
        )
        return run(command, binary.parent, VALGRIND_TIMEOUT_SECONDS)
    }

    override fun toString() = name

    companion object {
        const val EXPECTED_STDOUT_FILE = "expected-stdout.txt"
        const val EXPECTED_EXIT_CODE_FILE = "expected-exit-code.txt"
        private const val MODULES_DIRECTORY = "modules"
        /** names the modules that a module in [MODULES_DIRECTORY] uses, one per line */
        private const val USES_FILE = "uses.txt"
        /** the name of the object file with the standard library and the platform modules */
        const val BUILTINS = "builtins"
        /** its content is not relevant */
        const val VALGRIND_FILE = "valgrind.txt"
        const val VALGRIND_ERROR_EXIT_CODE = 99
        private const val VALGRIND_SUPPRESSIONS_FILE = "valgrind.supp"
        private const val COMPILE_TIMEOUT_SECONDS = 300L
        private const val RUN_TIMEOUT_SECONDS = 60L
        private const val VALGRIND_TIMEOUT_SECONDS = 300L
        private val NULL_DEVICE = java.io.File(if ("windows" in System.getProperty("os.name").lowercase()) "NUL" else "/dev/null")

        private fun run(command: List<String>, workingDirectory: Path, timeoutSeconds: Long): ProcessResult {
            val stdoutFile = Files.createTempFile("emerge-integration-test", ".stdout")
            val stderrFile = Files.createTempFile("emerge-integration-test", ".stderr")
            try {
                val process = ProcessBuilder(command)
                    .directory(workingDirectory.toFile())
                    .redirectInput(ProcessBuilder.Redirect.from(NULL_DEVICE))
                    .redirectOutput(stdoutFile.toFile())
                    .redirectError(stderrFile.toFile())
                    .start()
                if (!process.waitFor(timeoutSeconds, TimeUnit.SECONDS)) {
                    process.destroyForcibly()
                    throw AssertionError("`${command.joinToString(" ")}` did not finish within $timeoutSeconds seconds")
                }

                return ProcessResult(
                    process.exitValue(),
                    stdoutFile.readText().normalizeLineEndings(),
                    stderrFile.readText().normalizeLineEndings(),
                )
            } finally {
                Files.deleteIfExists(stdoutFile)
                Files.deleteIfExists(stderrFile)
            }
        }

        fun discover(programsDirectory: Path): List<EmergeProgram> {
            return Files.list(programsDirectory).use { entries ->
                entries
                    .filter { it.isDirectory() }
                    .map(::EmergeProgram)
                    .toList()
                    .sortedBy { it.name }
            }
        }

        private fun String.normalizeLineEndings() = replace("\r\n", "\n")
        private fun Path.yamlString() = "\"" + toAbsolutePath().toString().replace('\\', '/') + "\""
    }
}
