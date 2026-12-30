package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.UsageError
import com.github.ajalt.clikt.parameters.options.default
import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.types.path
import io.github.tmarsteel.emerge.toolchain.config.ConfigParseException
import io.github.tmarsteel.emerge.toolchain.config.InvalidProjectException
import io.github.tmarsteel.emerge.toolchain.config.ProjectConfig
import io.github.tmarsteel.emerge.toolchain.config.parseAsConfig
import java.nio.file.Path

/**
 * Compiles everything in a project, for users without a build tool.
 */
class CompileProjectCommand : TargetCommand(
    "compile-project",
    help = "Compiles all modules of a project, and links its executables",
) {
    private val projectFile: Path by option("--project", help = "The file that describes the project")
        .path(mustExist = true, canBeDir = false, mustBeReadable = true)
        .default(Path.of("emerge-project.yml"))
    private val profileName by option("--profile", help = "One of the profiles in the project file, or debug or release")
        .default(ProjectConfig.DEFAULT_PROFILE)
    private val executableNames by option("--executable", help = "Build only this executable, and the modules in it. Can be given multiple times")
        .multiple()

    override fun runForTarget() {
        if (!projectFile.toFile().isFile) {
            // the default is not checked when parsing the options
            throw UsageError("There is no $projectFile in this directory. Name the file that describes the project with --project")
        }
        val project = try {
            projectFile.parseAsConfig<ProjectConfig>()
        } catch (ex: ConfigParseException) {
            ex.illustrate(currentContext.terminal)
            throw CliktError("Failed to read the project file")
        }

        try {
            ProjectCompiler(project, profileName, target, compiler, echo = { echo(it) }).compile(executableNames)
        } catch (ex: InvalidProjectException) {
            throw CompilationAbortedException("$projectFile: ${ex.message}")
        }
    }
}
