package io.github.tmarsteel.emerge.integrationtests

import java.nio.file.Files
import java.nio.file.Path
import java.util.concurrent.TimeUnit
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

    /** process arguments after argv[0], one per line */
    val arguments: List<String> by lazy { readOptionalLines(ARGUMENTS_FILE) }

    /** additional environment variables for the process, one NAME=VALUE per line */
    val environmentVariables: Map<String, String> by lazy {
        readOptionalLines(ENVIRONMENT_FILE).associate { entry ->
            val separator = entry.indexOf('=')
            require(separator > 0) { "Invalid environment entry in ${directory.resolve(ENVIRONMENT_FILE)}: '$entry'" }
            entry.substring(0, separator) to entry.substring(separator + 1)
        }
    }

    private fun readOptionalLines(fileName: String): List<String> {
        val file = directory.resolve(fileName)
        return if (file.exists()) Files.readAllLines(file) else emptyList()
    }

    private fun readUses(moduleDirectory: Path): List<String> {
        val usesFile = moduleDirectory.resolve(USES_FILE)
        return if (usesFile.exists()) usesFile.readText().lines().map { it.trim() }.filter { it.isNotEmpty() } else emptyList()
    }

    class ProcessResult(val exitCode: Int, val stdout: String, val stderr: String)

    /** the module that is named like the program, and the ones in [MODULES_DIRECTORY] */
    val modules: List<Module> by lazy {
        val furtherModules = directory.resolve(MODULES_DIRECTORY)
            .takeIf { it.isDirectory() }
            ?.let { modulesDirectory ->
                Files.list(modulesDirectory).use { entries -> entries.toList() }
                    .sortedBy { it.name }
                    .map { moduleDirectory ->
                        Module(moduleDirectory.name, moduleDirectory.resolve("src"), readUses(moduleDirectory))
                    }
            }
            ?: emptyList()

        listOf(Module(name, sourceDirectory, furtherModules.map { it.name } + readUses(directory))) + furtherModules
    }

    class Module(
        val name: String,
        val sourceDirectory: Path,
        val uses: List<String>,
        /** see the option in the project file */
        val assumeChanged: Boolean = true,
    )

    /**
     * Runs the built toolchain the way a user does.
     */
    class Build(
        private val environment: TestEnvironment,
        name: String,
        val modules: List<Module>,
        /** the value for the option of the executable in the project file; `null` to leave it out */
        positionIndependentExecutable: Boolean? = null,
    ) {
        /** the working directory of the toolchain */
        val workDirectory: Path = environment.workDirectory.resolve(name)
        val outputDirectory: Path = workDirectory.resolve("out")
        val binary: Path = outputDirectory.resolve(EXECUTABLE_NAME)
        val projectFile: Path = workDirectory.resolve("emerge-project.yml")

        init {
            outputDirectory.toFile().deleteRecursively()
            workDirectory.resolve("modules").toFile().deleteRecursively()
            workDirectory.resolve("build").toFile().deleteRecursively()
            outputDirectory.createDirectories()

            projectFile.writeText(buildString {
                appendLine("build-directory: build")
                appendLine(if (modules.isEmpty()) "modules: {}" else "modules:")
                for (module in modules) {
                    appendLine("  ${module.name}:")
                    appendLine("    sources: ${module.sourceDirectory.yamlString()}")
                    appendLine("    uses: [${module.uses.joinToString()}]")
                    if (!module.assumeChanged) {
                        appendLine("    assume-changed: false")
                    }
                }
                if (modules.isNotEmpty()) {
                    appendLine("executables:")
                    appendLine("  $EXECUTABLE_NAME:")
                    appendLine("    module: ${modules.first().name}")
                    if (positionIndependentExecutable != null) {
                        appendLine("    position-independent-executable: $positionIndependentExecutable")
                    }
                }
                appendLine("profiles:")
                appendLine("  whole:")
                appendLine("    whole-program: true")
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

        /** where [compileModule] puts its results */
        val modulesDirectory: Path = workDirectory.resolve("modules")
        /** the interface file of the builtin modules; by default, the one that [compileBuiltins] writes */
        var builtins: Path = modulesDirectory.resolve("builtins.emi")

        fun interfaceFileOf(module: Module): Path = modulesDirectory.resolve("${module.name}.emi")

        /** all that this module uses, directly or indirectly */
        private fun Module.dependencies(): Set<Module> {
            val dependencies = LinkedHashSet<Module>()
            fun addDependenciesOf(module: Module) {
                modules.filter { it.name in module.uses }.filter(dependencies::add).forEach(::addDependenciesOf)
            }
            addDependenciesOf(this)
            return dependencies
        }

        /** where [compileProject] puts its results */
        fun projectOutputDirectory(profile: String): Path = workDirectory.resolve("build").resolve(environment.target).resolve(profile)

        fun compileProject(vararg arguments: String): ProcessResult = runToolchain(
            "compile-project", "--target", environment.target, *arguments,
        )

        fun compileModule(name: String, vararg furtherArguments: String): ProcessResult {
            val module = modules.single { it.name == name }
            return runToolchain(
                "compile-module",
                "--target", environment.target,
                "--output-directory", modulesDirectory.toString(),
                "--module", name,
                "--sources", module.sourceDirectory.toString(),
                *module.uses.flatMap { listOf("--uses", it) }.toTypedArray(),
                *(listOf(builtins) + module.dependencies().map(::interfaceFileOf)).flatMap { listOf("--dependency", it.toString()) }.toTypedArray(),
                *furtherArguments,
            )
        }

        fun compileBuiltins(): ProcessResult = runToolchain(
            "compile-module", "--builtins",
            "--target", environment.target,
            "--output-directory", modulesDirectory.toString(),
        )

        fun link(executableName: String = binary.name, vararg furtherArguments: String): ProcessResult = runToolchain(
            "link",
            "--target", environment.target,
            "--output-directory", outputDirectory.toString(),
            "--executable-name", executableName,
            *(modules.map(::interfaceFileOf) + listOf(builtins)).flatMap { listOf("--module", it.toString()) }.toTypedArray(),
            *furtherArguments,
        )

        fun runToolchain(vararg arguments: String): ProcessResult = run(
            listOf(
                environment.javaExecutable.toString(),
                "-jar", environment.toolchainJar.toString(),
                "--toolchain-config", environment.toolchainConfig.toString(),
                *arguments,
            ),
            workDirectory,
            COMPILE_TIMEOUT_SECONDS,
        )
    }

    fun execute(environment: TestEnvironment, binary: Path): ProcessResult {
        for (command in environment.executor.preparationsFor(binary)) {
            val result = run(command, binary.parent, RUN_TIMEOUT_SECONDS)
            if (result.exitCode != 0) {
                throw AssertionError("`${command.joinToString(" ")}` failed (exit code ${result.exitCode}):\n${result.stdout}\n${result.stderr}")
            }
        }

        return run(
            environment.executor.commandFor(binary, arguments, environmentVariables),
            binary.parent,
            RUN_TIMEOUT_SECONDS,
            environmentVariables,
        )
    }

    /** the exit code of the result is [VALGRIND_ERROR_EXIT_CODE] if valgrind found something, and the report is in stderr */
    fun executeInValgrind(environment: TestEnvironment, binary: Path): ProcessResult {
        val command = environment.executor.valgrindCommandFor(
            binary,
            environment.programsDirectory.resolve(VALGRIND_SUPPRESSIONS_FILE),
            VALGRIND_ERROR_EXIT_CODE,
            arguments,
            environmentVariables,
        )
        return run(command, binary.parent, VALGRIND_TIMEOUT_SECONDS, environmentVariables)
    }

    override fun toString() = name

    companion object {
        const val EXPECTED_STDOUT_FILE = "expected-stdout.txt"
        const val EXPECTED_EXIT_CODE_FILE = "expected-exit-code.txt"
        private const val ARGUMENTS_FILE = "arguments.txt"
        private const val ENVIRONMENT_FILE = "environment.txt"
        private const val MODULES_DIRECTORY = "modules"
        /** module names in the root or a nested module's uses.txt, one per line */
        private const val USES_FILE = "uses.txt"
        const val EXECUTABLE_NAME = "runnable"
        /** its content is not relevant */
        const val VALGRIND_FILE = "valgrind.txt"
        const val VALGRIND_ERROR_EXIT_CODE = 99
        private const val VALGRIND_SUPPRESSIONS_FILE = "valgrind.supp"
        private const val COMPILE_TIMEOUT_SECONDS = 300L
        private const val RUN_TIMEOUT_SECONDS = 60L
        private const val VALGRIND_TIMEOUT_SECONDS = 300L
        private val NULL_DEVICE = java.io.File(if ("windows" in System.getProperty("os.name").lowercase()) "NUL" else "/dev/null")

        private fun run(
            command: List<String>,
            workingDirectory: Path,
            timeoutSeconds: Long,
            additionalEnvironment: Map<String, String> = emptyMap(),
        ): ProcessResult {
            val stdoutFile = Files.createTempFile("emerge-integration-test", ".stdout")
            val stderrFile = Files.createTempFile("emerge-integration-test", ".stderr")
            try {
                val processBuilder = ProcessBuilder(command)
                    .directory(workingDirectory.toFile())
                    .redirectInput(ProcessBuilder.Redirect.from(NULL_DEVICE))
                    .redirectOutput(stdoutFile.toFile())
                    .redirectError(stderrFile.toFile())
                processBuilder.environment().putAll(additionalEnvironment)
                val process = processBuilder.start()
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
