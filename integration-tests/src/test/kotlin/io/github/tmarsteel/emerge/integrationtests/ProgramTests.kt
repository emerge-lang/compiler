package io.github.tmarsteel.emerge.integrationtests

import io.kotest.assertions.fail
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.shouldBe
import io.kotest.matchers.shouldNotBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.string.shouldNotContain
import java.nio.file.Path
import java.nio.file.Paths
import kotlin.io.path.exists
import kotlin.io.path.inputStream
import kotlin.io.path.readText
import kotlin.io.path.writeText

class ProgramTests : FreeSpec({
    val detection = TestEnvironment.detect()
    val environment = (detection as? TestEnvironment.Detection.Available)?.environment
    // written by tests of the frontend, see GENERATED_PROGRAMS; not checked in
    val generatedProgramsDirectory = Paths.get(System.getProperty("emerge.integration-tests.generated-programs"))
    val generatedPrograms = if (generatedProgramsDirectory.exists()) EmergeProgram.discover(generatedProgramsDirectory) else emptyList()
    if (environment != null) {
        // the tests mostly wait for other processes
        dispatcherAffinity = false
        concurrency = environment.parallelism
    }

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

    val builtins by lazy {
        EmergeProgram.Build(environment!!, "separately-compiled-builtins", emptyList())
            .also { it.compileBuiltins().shouldBeSuccessful("compiling the builtins") }
    }
    fun buildSeparately(program: EmergeProgram, workDirectoryName: String, modules: List<EmergeProgram.Module> = program.modules): EmergeProgram.Build {
        val build = EmergeProgram.Build(environment!!, workDirectoryName, modules)
        build.useBuiltinsOf(builtins)
        for (module in build.modulesInDependencyOrder) {
            build.compileModule(module.name).shouldBeSuccessful("compiling ${module.name}")
        }
        return build
    }

    for (program in programs) {
        "${program.name}, modules compiled separately".config(enabled = environment != null) {
            val build = buildSeparately(program, "${program.name}-separately")
            build.link().shouldBeSuccessful("linking ${program.name}")
            runAndCheck(program, environment!!, build.binary)
        }
    }

    "separate compilation" - {
        "after a change, only the changed module has to be compiled again".config(enabled = environment != null) {
            val program = programs.single { it.name == "multimodule" }
            val changedSources = environment!!.workDirectory.resolve("multimodule-changed-sources")
            changedSources.toFile().deleteRecursively()
            program.modules.single { it.name == "shapes" }.sourceDirectory.toFile().copyRecursively(changedSources.toFile())
            val build = buildSeparately(program, "multimodule-changed", program.modules.map {
                if (it.name == "shapes") EmergeProgram.Module(it.name, changedSources, it.uses) else it
            })
            build.link().shouldBeSuccessful("linking")
            program.execute(environment, build.binary).stdout shouldBe program.expectedStdout

            val changedFile = changedSources.resolve("shapes.em")
            changedFile.readText() shouldContain "a shape with area"
            changedFile.writeText(changedFile.readText().replace("a shape with area", "a changed shape with area"))
            build.compileModule("shapes").shouldBeSuccessful("compiling the changed module")
            build.link().shouldBeSuccessful("linking again")
            program.execute(environment, build.binary).stdout shouldBe program.expectedStdout.replace("a shape with area", "a changed shape with area")
        }

        "the sources of dependencies are not needed".config(enabled = environment != null) {
            val program = programs.single { it.name == "multimodule" }
            val movedSources = environment!!.workDirectory.resolve("multimodule-moved-sources")
            movedSources.toFile().deleteRecursively()
            program.modules.single { it.name == "shapes" }.sourceDirectory.toFile().copyRecursively(movedSources.toFile())
            val build = EmergeProgram.Build(environment, "multimodule-without-sources", program.modules.map {
                if (it.name == "shapes") EmergeProgram.Module(it.name, movedSources, it.uses) else it
            })
            build.useBuiltinsOf(builtins)
            build.compileModule("shapes").shouldBeSuccessful("compiling the dependency")

            // the directory has to exist, as it is in the project config
            movedSources.resolve("shapes.em").writeText("this is not emerge code")
            build.compileModule("sizes").shouldBeSuccessful("compiling a module that uses it")
            build.compileModule("multimodule").shouldBeSuccessful("compiling the main module")
            build.link().shouldBeSuccessful("linking")
            program.execute(environment, build.binary).stdout shouldBe program.expectedStdout
        }

        "a module can only be compiled after the ones it uses".config(enabled = environment != null) {
            val build = EmergeProgram.Build(environment!!, "missing-dependency", programs.single { it.name == "multimodule" }.modules)
            build.useBuiltinsOf(builtins)
            val result = build.compileModule("sizes")
            result.exitCode shouldBe 1
            result.stderr shouldContain "shapes.emi is missing"
            result.stderr shouldNotContain "builtins.emi"
        }

        "linking fails if" - {
            "a module is not compiled".config(enabled = environment != null) {
                val program = programs.single { it.name == "multimodule" }
                val build = EmergeProgram.Build(environment!!, "missing-module", program.modules)
                build.useBuiltinsOf(builtins)
                val result = build.link()
                result.exitCode shouldBe 1
                for (module in program.modules) {
                    result.stderr shouldContain "${module.name}.o is missing"
                }
                result.stderr shouldNotContain "builtins.o"
            }

            val shapes = programs.single { it.name == "multimodule" }.modules.single { it.name == "shapes" }
            "there is no main function".config(enabled = environment != null) {
                val result = buildSeparately(programs.first(), "no-main", listOf(shapes)).link()
                result.exitCode shouldBe 1
                result.stderr shouldContain "None of the modules has a main function"
            }

            "there are multiple main functions".config(enabled = environment != null) {
                val modules = listOf("hello", "atoms").map { name -> programs.single { it.name == name }.modules.single() }
                val result = buildSeparately(programs.first(), "multiple-mains", modules).link()
                result.exitCode shouldBe 1
                result.stderr shouldContain "Found multiple main functions"
            }
        }

        "compile-module rejects invalid arguments".config(enabled = environment != null) {
            val build = EmergeProgram.Build(environment!!, "invalid-arguments", programs.single { it.name == "hello" }.modules)
            for ((arguments, message) in listOf(
                emptyList<String>() to "either --module or --builtins",
                listOf("--builtins", "--module", "hello") to "either --module or --builtins",
                listOf("--module", "emerge.core") to "comes with the toolchain",
                listOf("--module", "unknown") to "no module unknown",
            )) {
                val result = build.runToolchain("compile-module", *arguments.toTypedArray())
                result.exitCode shouldNotBe 0
                result.stderr shouldContain message
            }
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

    val workDirectoryName = if (positionIndependentExecutable == null) program.name else "${program.name}-pie-$positionIndependentExecutable"
    val build = EmergeProgram.Build(environment, workDirectoryName, program.modules, positionIndependentExecutable)
    build.compile().shouldBeSuccessful("compiling ${program.name}")
    val binary = build.binary

    withClue("ELF file type of ${program.name}") {
        // position independent is the default
        elfFileType(binary) shouldBe if (positionIndependentExecutable == false) ELF_TYPE_EXECUTABLE else ELF_TYPE_SHARED_OBJECT
    }

    runAndCheck(program, environment, binary)
}

private fun EmergeProgram.ProcessResult.shouldBeSuccessful(activity: String) {
    if (exitCode != 0) {
        fail("$activity failed (exit code $exitCode):\n$stdout\n$stderr")
    }
}

private fun runAndCheck(program: EmergeProgram, environment: TestEnvironment, binary: Path) {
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
