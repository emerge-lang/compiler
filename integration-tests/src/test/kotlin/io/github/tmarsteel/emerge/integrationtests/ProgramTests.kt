package io.github.tmarsteel.emerge.integrationtests

import io.kotest.assertions.fail
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.shouldBe
import java.nio.file.Path
import java.nio.file.Paths
import kotlin.io.path.exists
import kotlin.io.path.inputStream

class ProgramTests : FreeSpec({
    val detection = TestEnvironment.detect()
    val environment = (detection as? TestEnvironment.Detection.Available)?.environment
    // written by tests of the frontend, see GENERATED_PROGRAMS; not checked in
    val generatedProgramsDirectory = Paths.get(System.getProperty("emerge.integration-tests.generated-programs"))
    val generatedPrograms = if (generatedProgramsDirectory.exists()) EmergeProgram.discover(generatedProgramsDirectory) else emptyList()
    val programs = EmergeProgram.discover(Paths.get(System.getProperty("emerge.integration-tests.programs"))) + generatedPrograms

    "generated programs" {
        val missing = GENERATED_PROGRAMS.filterKeys { name -> generatedPrograms.none { it.name == name } }
        if (missing.isNotEmpty()) {
            val message = missing.entries.joinToString(
                prefix = "Missing generated programs in $generatedProgramsDirectory; run these tests of the frontend first: ",
                transform = { (name, generator) -> "$generator (writes $name)" },
            )
            if (!TestEnvironment.isOptional) {
                fail("$message\nSet -D${TestEnvironment.PROPERTY_OPTIONAL}=true to skip them instead.")
            }
            println("SKIPPED: $message")
        }
    }

    "environment" {
        programs.shouldNotBeEmpty()
        if (detection is TestEnvironment.Detection.Unavailable) {
            val message = "Cannot run the ${programs.size} emerge programs: ${detection.reason}"
            if (!TestEnvironment.isOptional) {
                fail("$message\nSet -D${TestEnvironment.PROPERTY_OPTIONAL}=true to skip them instead.")
            }
            println("SKIPPED: $message")
        }
    }

    for (program in programs) {
        program.name.config(enabled = environment != null) {
            compileAndRun(program, environment!!, positionIndependentExecutable = null)
        }
    }

    // finding source locations depends on where the executable is loaded
    "stacktraces at a fixed address".config(enabled = environment?.supportsFixedAddressExecutables == true) {
        compileAndRun(programs.single { it.name == "stacktraces" }, environment!!, positionIndependentExecutable = false)
    }
})

private fun compileAndRun(program: EmergeProgram, environment: TestEnvironment, positionIndependentExecutable: Boolean?) {
    withClue("${program.directory.resolve(EmergeProgram.EXPECTED_STDOUT_FILE)} is missing") {
        program.directory.resolve(EmergeProgram.EXPECTED_STDOUT_FILE).exists() shouldBe true
    }

    val (compilation, binary) = program.compile(environment, positionIndependentExecutable)
    if (compilation.exitCode != 0 || !binary.exists()) {
        fail("${program.name} did not compile (exit code ${compilation.exitCode}):\n${compilation.stdout}\n${compilation.stderr}")
    }

    withClue("ELF file type of ${program.name}") {
        // position independent is the default
        elfFileType(binary) shouldBe if (positionIndependentExecutable == false) ELF_TYPE_EXECUTABLE else ELF_TYPE_SHARED_OBJECT
    }

    val execution = program.execute(environment, binary)
    withClue("stderr of ${program.name}:\n${execution.stderr}") {
        execution.stdout shouldBe program.expectedStdout
        execution.exitCode shouldBe program.expectedExitCode
    }

    if (program.isCheckedWithValgrind && environment.executor.supportsValgrind) {
        checkWithValgrind(program, environment, binary)
    }
}

private fun checkWithValgrind(program: EmergeProgram, environment: TestEnvironment, binary: Path) {
    if (!environment.executor.hasValgrind) {
        val message = "Cannot check ${program.name} for memory errors: valgrind is not usable"
        if (!TestEnvironment.isOptional) {
            fail("$message\nSet -D${TestEnvironment.PROPERTY_OPTIONAL}=true to skip this instead.")
        }
        println("SKIPPED: $message")
        return
    }

    val checkedExecution = program.executeInValgrind(environment, binary)
    withClue("${program.name} in valgrind:\n${checkedExecution.stderr}") {
        checkedExecution.exitCode shouldBe program.expectedExitCode
        checkedExecution.stdout shouldBe program.expectedStdout
    }
}

private const val ELF_TYPE_EXECUTABLE = 2
/** also the type of position independent executables */
private const val ELF_TYPE_SHARED_OBJECT = 3

/** @return e_type from the ELF header, for little endian files */
private fun elfFileType(binary: Path): Int {
    val header = binary.inputStream().use { it.readNBytes(18) }
    return header[16].toUByte().toInt() or (header[17].toUByte().toInt() shl 8)
}

/** name of the program to the test of the frontend that writes it */
private val GENERATED_PROGRAMS = mapOf(
    "subtypingspace" to "compiler.compiler.binding.type.RuntimeSubtypingTests",
)
