package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.PrintMessage
import com.github.ajalt.clikt.core.requireObject
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.required
import com.github.ajalt.clikt.parameters.options.validate
import com.github.ajalt.clikt.parameters.types.choice
import compiler.InternalCompilerError
import compiler.binding.context.SoftwareContext
import compiler.diagnostic.CompilerGeneratedInvalidCodeDiagnostic
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.ModuleWithoutSourcesDiagnostic
import compiler.diagnostic.rendering.MonospaceCanvas
import compiler.diagnostic.rendering.createBufferedMonospaceCanvas
import compiler.diagnostic.rendering.toMordantLines
import compiler.lexer.SourceSet
import compiler.lexer.lex
import compiler.parser.SourceFileRule
import compiler.parser.grammar.rule.MatchingResult
import compiler.util.CircularDependencyException
import compiler.util.sortedTopologically
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.IntrinsicsNotImplementedException
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.toolchain.config.ProjectConfig
import io.github.tmarsteel.emerge.toolchain.config.ToolchainConfig
import java.io.Closeable
import java.time.Clock
import java.time.Duration
import java.time.Instant
import kotlin.time.toKotlinDuration

object CompileCommand : CliktCommand() {
    private val toolchainConfig by requireObject<ToolchainConfig>()
    private val projectConfig by requireObject<ProjectConfig>()

    private val target by option("--target")
        .choice(backends)
        .required()
        .validate {
            require(it in projectConfig.targets) {
                "Target ${it.targetName} is not configured for the project"
            }
        }

    override fun run() {
        val toolchainConfigForBackend = toolchainConfig.backendConfigs[target]
            ?: throw CliktError("Missing toolchain configuration for target ${target.targetName}")
        val projectConfigForBackend = projectConfig.targets[target]
            ?: throw CliktError("Missing project configuration for target ${target.targetName}")
        val typeunsafeTarget = target as EmergeBackend<in Any, in Any>

        val swCtx = SoftwareContext()

        val measureClock = Clock.systemUTC()
        val startedAt = measureClock.instant()

        val coreModuleDef = ConfigModuleDefinition(EmergeConstants.CoreModule.NAME, toolchainConfig.frontend.coreModuleSources)
        val stdModuleDef = ConfigModuleDefinition(EmergeConstants.StdModule.NAME, toolchainConfig.frontend.stdModuleSources, uses = setOf(coreModuleDef.name))
        val targetModuleDefs = typeunsafeTarget.getTargetSpecificModules(toolchainConfigForBackend, projectConfigForBackend)
        val modulesToLoad = try {
            (listOf(coreModuleDef, stdModuleDef) + projectConfig.modules + targetModuleDefs).sortedByDependency(projectConfig.modules)
        }
        catch (ex: CircularDependencyException) {
            throw CliktError("There is a circular dependency between some modules; involved module: ${ex.involvedElement}")
        }

        var anyParseErrors = false
        val loadingDiagnosis = ProcessOnTheGoDiagnosis { echo(it) }
        for (moduleRef in modulesToLoad) {
            val moduleContext = swCtx.registerModule(moduleRef.name, moduleRef.uses)
            SourceSet.load(moduleRef.sourceDirectory, moduleRef.name, loadingDiagnosis)
                .also {
                    if (it.isEmpty()) {
                        echo(ModuleWithoutSourcesDiagnostic(moduleRef.name, moduleRef.sourceDirectory))
                    }
                }
                .map { SourceFileRule.match(lex(it, loadingDiagnosis), it) }
                .forEach { fileResult ->
                    when (fileResult) {
                        is MatchingResult.Success -> try {
                            moduleContext.addSourceFile(fileResult.item)
                        } catch (ex: Exception) {
                            echo("Error while binding ${fileResult.item.lexerFile}")
                            throw ex
                        }
                        is MatchingResult.Error -> {
                            echo(fileResult.diagnostic)
                            anyParseErrors = true
                        }
                    }
                }
        }

        loadingDiagnosis.close()
        if (loadingDiagnosis.nErrors > 0uL) {
            anyParseErrors = true
        }

        val lexicalCompleteAt = measureClock.instant()

        if (anyParseErrors) {
            throw PrintMessage(
                "Could not parse the source-code",
                statusCode = 1,
                printError = true,
            )
        }

        val semanticCompleteAt: Instant
        ProcessOnTheGoDiagnosis {
            if (it.severity > Diagnostic.Severity.CONSECUTIVE) {
                echo(it)
            }
        }.use { diagnosis ->
            swCtx.doSemanticAnalysis(diagnosis)
            semanticCompleteAt = measureClock.instant()

            // reports errors in generated code, so they are included in the sum
            diagnosis.close()
            echo("Errors: ${diagnosis.nReportedErrors}, Warnings: ${diagnosis.nReportedWarnings}")

            if (diagnosis.nErrors > 0uL) {
                throw PrintMessage(
                    "The provided program is not valid",
                    statusCode = 1,
                    printError = true,
                )
            }
        }

        val irSwCtx = swCtx.toBackendIr()
        val backendStartedAt = measureClock.instant()
        try {
            typeunsafeTarget.emit(toolchainConfigForBackend, projectConfigForBackend, irSwCtx)
        } catch (ex: IntrinsicsNotImplementedException) {
            // not a bug in the compiler, so the stack trace is of no use
            throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
        } catch (ex: CodeGenerationException) {
            echo("The backend failed to generate code.")
            throw ex
        }
        val backendDoneAt = measureClock.instant()

        echo("----------")
        echo("lexical analysis: ${elapsedBetween(startedAt, lexicalCompleteAt)}")
        echo("semantic analysis: ${elapsedBetween(lexicalCompleteAt, semanticCompleteAt)}")
        echo("backend: ${elapsedBetween(backendStartedAt, backendDoneAt)}")
        echo("total time: ${elapsedBetween(startedAt, backendDoneAt)}")
    }

    private val diagnosticEchoCanvas = createBufferedMonospaceCanvas(MonospaceCanvas.RenderTargetInfo(8))
    private fun echo(diagnostic: Diagnostic) {
        diagnostic.render(diagnosticEchoCanvas)
        echo(diagnosticEchoCanvas.toMordantLines())
        diagnosticEchoCanvas.clear()
        echo()
    }
}

fun main(args: Array<String>) {
    if (backends.isEmpty()) {
        throw InternalCompilerError("No backends found!")
    }
    CompileCommand.main(args)
}

private val Iterable<Diagnostic>.containsErrors
    get() = map(Diagnostic::severity).any { it.level >= Diagnostic.Severity.ERROR.level }

private fun elapsedBetween(start: Instant, end: Instant): String {
    val duration = Duration.between(start, end).toKotlinDuration()
    // there is no function that automatically chooses the right unit AND limits fractional digits
    // so we'll use toString() to pick the unit, and some regex magic to limit to 3 fractional digits, not rounding
    return duration.toString()
        .replace(Regex("(?<=\\.\\d{3})\\d+"), "")
        .replace(".000", "")
}

/**
 * The order of the modules is the order in which their global variables get initialized, so that the global
 * variables of a module are initialized after those of the modules it depends on.
 *
 * @param projectModules these can use the platform module without declaring it, so they are sorted after it. The
 * core and std modules use it, too; but the platform module in turn depends on them, so there is no such order
 * for these.
 */
private fun Iterable<ConfigModuleDefinition>.sortedByDependency(projectModules: Collection<ConfigModuleDefinition>): List<ConfigModuleDefinition> {
    val projectModuleNames = projectModules.map { it.name }.toSet()
    return sortedTopologically { m, dep ->
        dep.name in m.uses
            || dep.name in m.implicitlyUses
            || (dep.name == EmergeConstants.PlatformModule.NAME && m.name in projectModuleNames)
    }
}

private class ProcessOnTheGoDiagnosis(private val process: (Diagnostic) -> Unit) : Diagnosis, Closeable {
    private val seen = HashSet<Diagnostic>()
    private val errorsInGeneratedCode = HashSet<Diagnostic>()
    /** counts duplicates, too: this is used to tell whether some code produced any errors, reported before or not */
    override var nErrors: ULong = 0uL
        private set
    /** the number of errors passed to [process] */
    var nReportedErrors: ULong = 0uL
        private set
    /** the number of warnings passed to [process] */
    var nReportedWarnings: ULong = 0uL
        private set

    private var hasErrorInUserSuppliedCode = false
    private var closed = false

    override fun add(finding: Diagnostic) {
        check(!closed)
        if (finding.severity >= Diagnostic.Severity.ERROR) {
            nErrors++
            if (!finding.span.generated) {
                hasErrorInUserSuppliedCode = true
            }
        }

        if (finding.span.generated) {
            if (finding.severity >= Diagnostic.Severity.ERROR) {
                errorsInGeneratedCode.add(finding)
            }
        } else {
            if (seen.add(finding)) {
                report(finding)
            }
        }
    }

    private fun report(finding: Diagnostic) {
        when (finding.severity) {
            Diagnostic.Severity.ERROR -> nReportedErrors++
            Diagnostic.Severity.WARNING -> nReportedWarnings++
            else -> {}
        }
        process(finding)
    }

    override fun hasSameDrainAs(other: Diagnosis): Boolean {
        return other === this || other.hasSameDrainAs(this)
    }

    override fun close() {
        if (closed) {
            return
        }

        closed = true

        if (!hasErrorInUserSuppliedCode && nErrors > 0uL) {
            report(CompilerGeneratedInvalidCodeDiagnostic())
            errorsInGeneratedCode.forEach(::report)
        }
    }
}