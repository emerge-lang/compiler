package io.github.tmarsteel.emerge.integrationtests

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import kotlin.io.path.appendText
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

    /**
     * Runs the built toolchain the way a user does.
     * @param positionIndependentExecutable the value for the option in the project config; `null` to leave it out
     * @return the result of the compiler, and where it put the binary
     */
    fun compile(environment: TestEnvironment, positionIndependentExecutable: Boolean? = null): Pair<ProcessResult, Path> {
        val workDirectoryName = if (positionIndependentExecutable == null) name else "$name-pie-$positionIndependentExecutable"
        val workDirectory = environment.workDirectory.resolve(workDirectoryName)
        val outputDirectory = workDirectory.resolve("out")
        outputDirectory.toFile().deleteRecursively()
        outputDirectory.createDirectories()

        val projectConfig = workDirectory.resolve("emerge-build.yml")
        projectConfig.writeText("""
            modules:
              - name: $name
                sources: ${sourceDirectory.yamlString()}
            targets:
              ${environment.target}:
                output-directory: ${outputDirectory.yamlString()}
        """.trimIndent())
        if (positionIndependentExecutable != null) {
            projectConfig.appendText("\n    position-independent-executable: $positionIndependentExecutable\n")
        }

        val result = run(
            listOf(
                environment.javaExecutable.toString(),
                "-jar", environment.toolchainJar.toString(),
                "--toolchain-config", environment.toolchainConfig.toString(),
                "project",
                "--project-config", projectConfig.toString(),
                "compile",
                "--target", environment.target,
            ),
            workDirectory,
            COMPILE_TIMEOUT_SECONDS,
        )

        return Pair(result, outputDirectory.resolve("runnable"))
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

    override fun toString() = name

    companion object {
        const val EXPECTED_STDOUT_FILE = "expected-stdout.txt"
        const val EXPECTED_EXIT_CODE_FILE = "expected-exit-code.txt"
        /** its content is not relevant */
        const val VALGRIND_FILE = "valgrind.txt"
        const val VALGRIND_ERROR_EXIT_CODE = 99
        private const val VALGRIND_SUPPRESSIONS_FILE = "valgrind.supp"
        private const val COMPILE_TIMEOUT_SECONDS = 300L
        private const val RUN_TIMEOUT_SECONDS = 60L
        private const val VALGRIND_TIMEOUT_SECONDS = 300L
        private val NULL_DEVICE = java.io.File(if ("windows" in System.getProperty("os.name").lowercase()) "NUL" else "/dev/null")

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
