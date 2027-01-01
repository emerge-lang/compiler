package io.github.tmarsteel.emerge.integrationtests

import kotlin.io.path.invariantSeparatorsPathString
import kotlin.io.path.deleteExisting
import kotlin.io.path.name
import kotlin.io.path.copyTo
import kotlin.io.path.createDirectories
import kotlin.io.path.readBytes
import kotlin.io.path.writeBytes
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
            .builtins
    }
    fun buildSeparately(program: EmergeProgram, workDirectoryName: String, modules: List<EmergeProgram.Module> = program.modules): EmergeProgram.Build {
        val build = EmergeProgram.Build(environment!!, workDirectoryName, modules)
        build.builtins = builtins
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
            build.builtins = builtins
            build.compileModule("shapes").shouldBeSuccessful("compiling the dependency")

            movedSources.toFile().deleteRecursively()
            build.compileModule("sizes").shouldBeSuccessful("compiling a module that uses it")
            build.compileModule("multimodule").shouldBeSuccessful("compiling the main module")
            build.link().shouldBeSuccessful("linking")
            program.execute(environment, build.binary).stdout shouldBe program.expectedStdout
        }

        "a module can only be compiled after the ones it uses".config(enabled = environment != null) {
            val build = EmergeProgram.Build(environment!!, "missing-dependency", programs.single { it.name == "multimodule" }.modules)
            build.builtins = builtins
            val result = build.compileModule("sizes")
            result.exitCode shouldBe 1
            result.stderr shouldContain "shapes.emi is missing"
            result.stderr shouldNotContain "builtins.emi"
        }

        "linking fails if" - {
            "a module is not compiled".config(enabled = environment != null) {
                val program = programs.single { it.name == "multimodule" }
                val build = EmergeProgram.Build(environment!!, "missing-module", program.modules)
                build.builtins = builtins
                val result = build.link()
                result.exitCode shouldBe 1
                for (module in program.modules) {
                    result.stderr shouldContain "${module.name}.o is missing"
                    result.stderr shouldContain "${module.name}.emi is missing"
                }
                result.stderr shouldNotContain "builtins"
            }

            "a module that another one uses is not given".config(enabled = environment != null) {
                val program = programs.single { it.name == "multimodule" }
                val build = buildSeparately(program, "incomplete-link")
                val incompleteBuild = EmergeProgram.Build(environment!!, "incomplete-link-without-shapes", program.modules.filter { it.name != "shapes" })
                incompleteBuild.builtins = builtins
                incompleteBuild.modules.forEach { module ->
                    for (extension in listOf("emi", "o")) {
                        val name = "${module.name}.$extension"
                        incompleteBuild.modulesDirectory.createDirectories()
                        build.modulesDirectory.resolve(name).copyTo(incompleteBuild.modulesDirectory.resolve(name))
                    }
                }
                val result = incompleteBuild.link()
                result.exitCode shouldBe 1
                result.stderr shouldContain "uses shapes, but there is no interface file for that"
            }

            "a module is from another version of the compiler".config(enabled = environment != null) {
                val build = buildSeparately(programs.single { it.name == "hello" }, "other-compiler-version")
                val interfaceFile = build.interfaceFileOf(build.modules.single())
                // the version comes after the magic number and its own length
                interfaceFile.writeBytes(interfaceFile.readBytes().also { it[8] = '!'.code.toByte() })
                val result = build.link()
                result.exitCode shouldBe 1
                result.stderr shouldContain "has to be compiled again"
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

            "the entrypoint module decides which main function starts the program".config(enabled = environment != null) {
                val hello = programs.single { it.name == "hello" }
                val atoms = programs.single { it.name == "atoms" }
                val withoutMain = programs.single { it.name == "multimodule" }.modules.single { it.name == "shapes" }
                val build = buildSeparately(hello, "entrypoint", listOf(hello.modules.single(), atoms.modules.single(), withoutMain))

                for (program in listOf(hello, atoms)) {
                    val name = program.modules.single().name
                    build.link(name, "--entrypoint-module", name).shouldBeSuccessful("linking with the main function of $name")
                    program.execute(environment!!, build.outputDirectory.resolve(name)).stdout shouldBe program.expectedStdout
                }

                val withoutMainResult = build.link("no-main-in-entrypoint", "--entrypoint-module", withoutMain.name)
                withoutMainResult.exitCode shouldBe 1
                withoutMainResult.stderr shouldContain "The module ${withoutMain.name} is meant to start the program, but it has no main function"

                val unknownResult = build.link("unknown-entrypoint", "--entrypoint-module", "unknown")
                unknownResult.exitCode shouldBe 1
                unknownResult.stderr shouldContain "The entrypoint module unknown is not among the modules of the program"
            }
        }

        "the results don't depend on the machine, nor on where the sources are".config(enabled = environment != null) {
            val shapes = programs.single { it.name == "multimodule" }.modules.single { it.name == "shapes" }
            val results = listOf("reproducible-a", "reproducible-b").map { name ->
                val build = EmergeProgram.Build(environment!!, name, listOf(shapes))
                val sources = build.workDirectory.resolve("sources")
                sources.toFile().deleteRecursively()
                shapes.sourceDirectory.toFile().copyRecursively(sources.toFile())
                build.compileBuiltins().shouldBeSuccessful("compiling the builtins")
                build.runToolchain(
                    "compile-module", "--target", environment.target, "--output-directory", "modules",
                    "--module", "shapes", "--sources", "sources", "--dependency", "modules/builtins.emi",
                    "--target-option", "emit-debug-info=true",
                ).shouldBeSuccessful("compiling")
                build.modulesDirectory
            }
            for (name in listOf("builtins", "shapes")) {
                for (extension in listOf("o", "emi", "emi-src")) {
                    withClue("$name.$extension") {
                        val (first, second) = results.map { it.resolve("$name.$extension").readBytes() }
                        first.contentEquals(second) shouldBe true
                    }
                }
            }
        }

        "files that had no influence are reported".config(enabled = environment != null) {
            val build = buildSeparately(programs.single { it.name == "multimodule" }, "unused-inputs")
            val listFile = build.workDirectory.resolve("unused.txt")
            build.compileModule("sizes", "--unused-inputs-list", listFile.toString()).shouldBeSuccessful("compiling")
            listFile.readText().lines().filter { it.isNotEmpty() } shouldBe
                listOf(builtins, build.interfaceFileOf(build.modules.single { it.name == "shapes" })).map { it.invariantSeparatorsPathString + "-src" }
        }

        "two programs in the same directory".config(enabled = environment != null) {
            val program = programs.single { it.name == "hello" }
            val build = buildSeparately(program, "two-programs")
            build.link("first").shouldBeSuccessful("linking the first program")
            build.link("second", "--target-option", "position-independent-executable=true").shouldBeSuccessful("linking the second program")
            program.execute(environment!!, build.outputDirectory.resolve("first")).stdout shouldBe program.expectedStdout
            program.execute(environment, build.outputDirectory.resolve("second")).stdout shouldBe program.expectedStdout
        }

        "at a fixed address".config(enabled = environment?.supportsFixedAddressExecutables == true) {
            val build = buildSeparately(programs.single { it.name == "hello" }, "separately-fixed-address")
            build.link(build.binary.name, "--target-option", "position-independent-executable=false").shouldBeSuccessful("linking")
            elfFileType(build.binary) shouldBe ELF_TYPE_EXECUTABLE
        }

        "invalid arguments are rejected".config(enabled = environment != null) {
            val build = EmergeProgram.Build(environment!!, "invalid-arguments", programs.single { it.name == "hello" }.modules)
            build.builtins = builtins
            val sources = build.modules.single().sourceDirectory.toString()
            val target = listOf("--target", environment.target)
            val compile = listOf("compile-module") + target + listOf("--output-directory", build.modulesDirectory.toString())
            val compileHello = compile + listOf("--module", "hello", "--sources", sources)
            val withBuiltins = compileHello + listOf("--dependency", builtins.toString())
            for ((arguments, message) in listOf(
                compile to "either --module or --builtins",
                compile + listOf("--builtins", "--module", "hello") to "either --module or --builtins",
                compile + listOf("--builtins", "--sources", sources) to "no meaning for --builtins",
                compile + listOf("--module", "hello") to "--sources is missing",
                compile + listOf("--module", "emerge.core", "--sources", sources) to "comes with the toolchain",
                compile + listOf("--module", "a b", "--sources", sources) to "not a valid name for a module",
                compileHello to "interface of the builtin modules is missing",
                withBuiltins + listOf("--dependency", builtins.toString()) to "given more than once",
                withBuiltins + listOf("--dependency", "nothing.emi") to "nothing.emi is missing",
                withBuiltins + listOf("--dependency", "nothing.o") to "not a module interface file",
                withBuiltins + listOf("--uses", "unknown") to "uses unknown, but there is no interface file for that",
                withBuiltins + listOf("--target-option", "unknown=true") to "no --target-option unknown",
                withBuiltins + listOf("--target-option", "emit-debug-info=maybe") to "Invalid value for --target-option",
                listOf("link") + target + listOf("--output-directory", ".", "--executable-name", "a/b", "--module", builtins.toString()) to "must be the name of a file",
            )) {
                withClue(arguments.joinToString(" ")) {
                    val result = build.runToolchain(*arguments.toTypedArray())
                    result.exitCode shouldNotBe 0
                    // clikt wraps long lines
                    result.stderr.replace(Regex("\\s+"), " ") shouldContain message
                }
            }
        }
    }

    "compile-project" - {
        /** @param assumeChanged whether the sources of the two modules that `multimodule` uses are assumed to have changed */
        fun createMultimodule(name: String, assumeChanged: Boolean): EmergeProgram.Build {
            val sources = environment!!.workDirectory.resolve("$name-sources")
            sources.toFile().deleteRecursively()
            return EmergeProgram.Build(environment, name, programs.single { it.name == "multimodule" }.modules.map {
                val copy = sources.resolve(it.name)
                it.sourceDirectory.toFile().copyRecursively(copy.toFile())
                EmergeProgram.Module(it.name, copy, it.uses, assumeChanged || it.name == "multimodule")
            })
        }
        /** @return the names of the modules in the order of their compilation */
        fun EmergeProgram.ProcessResult.compiledModules() = Regex("== Compiling (?:module )?(\\S+)").findAll(stdout).map { it.groupValues[1] }.toList()
        fun EmergeProgram.Build.changeShapes() {
            val file = modules.single { it.name == "shapes" }.sourceDirectory.resolve("shapes.em")
            file.writeText(file.readText().replace("a shape with area", "a changed shape with area"))
        }
        val STANDARD_LIBRARY = "the"

        "compiles modules assumed to be changed, and reuses the others".config(enabled = environment != null) {
            val program = programs.single { it.name == "multimodule" }
            val build = createMultimodule("project-reuse", assumeChanged = false)
            val executable = build.projectOutputDirectory("debug").resolve(EmergeProgram.EXECUTABLE_NAME)

            val first = build.compileProject()
            first.shouldBeSuccessful("compiling")
            first.compiledModules() shouldBe listOf(STANDARD_LIBRARY, "shapes", "sizes", "multimodule")
            program.execute(environment!!, executable).stdout shouldBe program.expectedStdout

            build.changeShapes()
            val second = build.compileProject()
            second.shouldBeSuccessful("compiling again")
            second.compiledModules() shouldBe listOf("multimodule")
            program.execute(environment, executable).stdout shouldBe program.expectedStdout

            // what uses it has to be compiled, too; although it is not assumed to be changed
            build.projectOutputDirectory("debug").resolve("modules").resolve("shapes.emi").deleteExisting()
            val third = build.compileProject()
            third.shouldBeSuccessful("compiling after deleting a file")
            third.compiledModules() shouldBe listOf("shapes", "sizes", "multimodule")
            program.execute(environment, executable).stdout shouldBe program.expectedStdout.replace("a shape with area", "a changed shape with area")
        }

        "modules are assumed to be changed by default".config(enabled = environment != null) {
            val build = createMultimodule("project-changed", assumeChanged = true)
            build.compileProject().shouldBeSuccessful("compiling")
            build.compileProject().compiledModules() shouldBe listOf("shapes", "sizes", "multimodule")
        }

        "the executable is started by the main function of its module".config(enabled = environment != null) {
            val program = programs.single { it.name == "multimodule" }
            // the main function is in multimodule; this names a module that has none
            for (profile in listOf("debug", "whole")) {
                val build = createMultimodule("project-no-main-$profile", assumeChanged = false)
                build.projectFile.writeText(build.projectFile.readText().replace("module: multimodule", "module: shapes"))
                val result = build.compileProject("--profile", profile)
                result.exitCode shouldBe 1
                // as a whole: the diagnostic, on standard output. Module by module: link reports it, on standard error
                (result.stdout + result.stderr).replace(Regex("\\s+"), " ") shouldContain "The module shapes is meant to start the program, but it has no main function"
            }
        }

        "results of another version of the compiler are not reused".config(enabled = environment != null) {
            val build = createMultimodule("project-other-version", assumeChanged = false)
            build.compileProject().shouldBeSuccessful("compiling")
            val interfaceFile = build.projectOutputDirectory("debug").resolve("modules").resolve("builtins.emi")
            interfaceFile.writeBytes(interfaceFile.readBytes().also { it[8] = '!'.code.toByte() })
            build.compileProject().compiledModules() shouldBe listOf(STANDARD_LIBRARY, "shapes", "sizes", "multimodule")
        }

        "reports the errors of all modules".config(enabled = environment != null) {
            val build = createMultimodule("project-errors", assumeChanged = false)
            val independentModule = build.workDirectory.resolve("independent").createDirectories()
            independentModule.resolve("a.em").writeText("package independent\nfn wrong() -> S32 = \"b\"\n")
            build.projectFile.writeText(build.projectFile.readText().replace("modules:\n", "modules:\n  independent:\n    sources: independent\n"))
            val shapesFile = build.modules.single { it.name == "shapes" }.sourceDirectory.resolve("shapes.em")
            shapesFile.writeText(shapesFile.readText() + "\nfn wrong() -> S32 = \"b\"\n")

            val result = build.compileProject()
            result.exitCode shouldBe 1
            result.compiledModules() shouldBe listOf(STANDARD_LIBRARY, "independent", "shapes")
            result.stderr shouldContain "failed to compile: independent, shapes"
            result.stderr shouldContain "were skipped: sizes, multimodule"
        }

        "compiles for this machine by default".config(enabled = environment?.executor == TestEnvironment.Executor.NATIVE) {
            val program = programs.single { it.name == "hello" }
            val build = EmergeProgram.Build(environment!!, "project-default-target", program.modules)
            build.runToolchain("compile-project", "--profile", "release", "--executable", EmergeProgram.EXECUTABLE_NAME).shouldBeSuccessful("compiling")
            program.execute(environment, build.projectOutputDirectory("release").resolve(EmergeProgram.EXECUTABLE_NAME)).stdout shouldBe program.expectedStdout
        }

        "invalid projects are rejected".config(enabled = environment != null) {
            val build = EmergeProgram.Build(environment!!, "project-invalid", programs.single { it.name == "hello" }.modules)
            val valid = build.projectFile.readText()
            for ((original, replacement, message) in listOf(
                Triple("uses: []", "uses: [unknown]", "uses unknown, which is not in the project"),
                Triple("module: hello", "module: unknown", "made of the module unknown, which is not in the project"),
                Triple("  runnable:\n    module: hello", "  runnable:", "Missing property module"),
                Triple("  hello:", "  emerge.std.foo:", "conflicts with emerge.std"),
                Triple("  hello:", "  \"a b\":", "a b is not a valid name for a module"),
                Triple("  whole:", "  whole:\n    extends: whole", "extends itself: whole -> whole"),
                Triple("  whole:", "  whole:\n    extends: unknown", "no profile unknown"),
                Triple("  runnable:", "  modules:", "modules cannot be the name of an executable"),
                Triple("uses: []", "use: []", "Unknown property use"),
                Triple("build-directory: build", "", "Missing property build-directory"),
            )) {
                withClue("$original -> $replacement") {
                    valid shouldContain original
                    build.projectFile.writeText(valid.replace(original, replacement))
                    val result = build.compileProject()
                    result.exitCode shouldNotBe 0
                    result.stderr.replace(Regex("\\s+"), " ") shouldContain message
                }
            }
            build.projectFile.writeText(valid)
            build.compileProject("--profile", "unknown").stderr shouldContain "no profile unknown"
            build.compileProject("--executable", "unknown").stderr shouldContain "no executable unknown"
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
    build.compileProject("--profile", "whole").shouldBeSuccessful("compiling ${program.name}")
    val binary = build.projectOutputDirectory("whole").resolve(EmergeProgram.EXECUTABLE_NAME)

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
