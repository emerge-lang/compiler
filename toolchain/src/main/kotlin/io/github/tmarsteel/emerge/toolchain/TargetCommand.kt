package io.github.tmarsteel.emerge.toolchain

import compiler.moduleinterface.InvalidModuleInterfaceException
import compiler.moduleinterface.ModuleInterface
import compiler.moduleinterface.ModuleInterfaceWriter
import java.nio.file.Path
import kotlin.io.path.createParentDirectories
import kotlin.io.path.deleteIfExists
import kotlin.io.path.isRegularFile
import kotlin.io.path.writeBytes
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.PrintMessage
import com.github.ajalt.clikt.core.requireObject
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.required
import com.github.ajalt.clikt.parameters.options.validate
import com.github.ajalt.clikt.parameters.types.choice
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
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.IntrinsicsNotImplementedException
import io.github.tmarsteel.emerge.backend.api.LinkingException
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.toolchain.config.ProjectConfig
import io.github.tmarsteel.emerge.toolchain.config.ToolchainConfig
import java.io.Closeable
import java.time.Clock
import java.time.Duration
import kotlin.time.toKotlinDuration

/**
 * Base for the commands that build a project, or parts of it, for one of its targets.
 */
abstract class TargetCommand : CliktCommand() {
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

    private val clock = Clock.systemUTC()
    private val startedAt = clock.instant()
    /** the names of the finished phases, and how long they took */
    private val phases = ArrayList<Pair<String, Duration>>()

    private fun <T> measurePhase(name: String, action: () -> T): T {
        val phaseStartedAt = clock.instant()
        val result = action()
        phases.add(name to Duration.between(phaseStartedAt, clock.instant()))
        return result
    }

    protected fun echoElapsedTimes() {
        echo("----------")
        for ((name, duration) in phases) {
            echo("$name: ${duration.format()}")
        }
        echo("total time: ${Duration.between(startedAt, clock.instant()).format()}")
    }

    @Suppress("UNCHECKED_CAST")
    private val typeunsafeTarget get() = target as EmergeBackend<in Any, in Any>
    private val toolchainConfigForBackend: Any get() = toolchainConfig.backendConfigs[target]
        ?: throw CliktError("Missing toolchain configuration for target ${target.targetName}")
    private val projectConfigForBackend: Any get() = projectConfig.targets[target]
        ?: throw CliktError("Missing project configuration for target ${target.targetName}")

    protected val projectModules: List<ConfigModuleDefinition> get() = projectConfig.modules

    /** the modules that are part of every program, see [CompilationUnit.Builtins] */
    protected val builtinModules: List<ConfigModuleDefinition> by lazy {
        val coreModule = ConfigModuleDefinition(EmergeConstants.CoreModule.NAME, toolchainConfig.frontend.coreModuleSources)
        val stdModule = ConfigModuleDefinition(EmergeConstants.StdModule.NAME, toolchainConfig.frontend.stdModuleSources, uses = setOf(coreModule.name))
        listOf(coreModule, stdModule) + typeunsafeTarget.getTargetSpecificModules(toolchainConfigForBackend, projectConfigForBackend)
    }

    /**
     * @param projectModules the modules to use in addition to the [builtinModules]
     * @return all of these modules, in the order in which their global variables get initialized
     */
    protected fun sortByDependency(projectModules: Collection<ConfigModuleDefinition>): List<ConfigModuleDefinition> {
        return try {
            (builtinModules + projectModules).sortedByDependency(projectModules)
        }
        catch (ex: CircularDependencyException) {
            throw CliktError("There is a circular dependency between some modules; involved module: ${ex.involvedElement}")
        }
    }

    protected val builtinsUnit: CompilationUnit by lazy { CompilationUnit.Builtins(builtinModules.map { it.name }.toSet()) }

    /**
     * Compiles [unit].
     * @param modulesToLoad the modules to load the source code of: the ones in the [unit], and the ones that these depend
     * on and that are not in [compiledDependencies].
     * @param compiledDependencies units that are compiled already, only their interface is loaded
     * @param writeInterface whether to write an interface for the [unit], so that it can be in [compiledDependencies]
     */
    protected fun compile(
        unit: CompilationUnit,
        modulesToLoad: List<ConfigModuleDefinition>,
        compiledDependencies: List<CompilationUnit> = emptyList(),
        writeInterface: Boolean = false,
    ) {
        val interfaceFile = if (writeInterface) getModuleInterfaceFile(unit) else null
        // should compiling fail, nothing must be compiled against the outdated one
        interfaceFile?.deleteIfExists()

        val swCtx = SoftwareContext()
        if (compiledDependencies.isNotEmpty()) {
            measurePhase("loading interfaces") { loadInterfaces(swCtx, compiledDependencies) }
        }
        measurePhase("lexical analysis") { loadSources(swCtx, modulesToLoad) }
        measurePhase("semantic analysis") { analyze(swCtx) }
        val irSwCtx = swCtx.toBackendIr()
        measurePhase("backend") {
            runBackend { typeunsafeTarget.compile(toolchainConfigForBackend, projectConfigForBackend, irSwCtx, unit) }
        }
        if (interfaceFile != null) {
            measurePhase("writing the interface") {
                val written = ModuleInterfaceWriter.write(
                    unit.modules.map(swCtx::getRegisteredModule),
                    COMPILER_VERSION,
                    includeAll = unit is CompilationUnit.Builtins,
                )
                interfaceFile.createParentDirectories()
                locationsFileOf(interfaceFile).writeBytes(written.locationsFile)
                interfaceFile.writeBytes(written.interfaceFile)
            }
        }
    }

    private fun getModuleInterfaceFile(unit: CompilationUnit): Path = typeunsafeTarget.getModuleInterfaceFile(projectConfigForBackend, unit)
        ?: throw CliktError("Target ${target.targetName} doesn't support compiling modules separately")

    /** see [ModuleInterfaceWriter.Result.locationsFile] */
    private fun locationsFileOf(interfaceFile: Path) = interfaceFile.resolveSibling(interfaceFile.fileName.toString() + "-src")

    private fun loadInterfaces(swCtx: SoftwareContext, units: List<CompilationUnit>) {
        val missingUnits = units.filterNot { getModuleInterfaceFile(it).isRegularFile() }
        if (missingUnits.isNotEmpty()) {
            throw PrintMessage(
                missingUnits.joinToString(
                    prefix = "Some modules have to be compiled first:\n",
                    transform = { "  ${it.modules.joinToString()} (${getModuleInterfaceFile(it)} is missing)" },
                    separator = "\n",
                ),
                statusCode = 1,
                printError = true,
            )
        }

        for (unit in units) {
            val interfaceFile = getModuleInterfaceFile(unit)
            reportInvalidInterfaces {
                swCtx.registerModules(ModuleInterface.read(interfaceFile, locationsFileOf(interfaceFile), COMPILER_VERSION))
            }
        }
    }

    private fun <T> reportInvalidInterfaces(action: () -> T): T = try {
        action()
    } catch (ex: InvalidModuleInterfaceException) {
        throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
    }

    protected fun link(units: List<CompilationUnit>, modulesInInitializationOrder: List<ConfigModuleDefinition>) {
        measurePhase("linking") {
            runBackend {
                typeunsafeTarget.link(toolchainConfigForBackend, projectConfigForBackend, units, modulesInInitializationOrder.map { it.name })
            }
        }
    }

    private fun runBackend(action: () -> Unit) {
        try {
            action()
        } catch (ex: IntrinsicsNotImplementedException) {
            // not a bug in the compiler, so the stack trace is of no use
            throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
        } catch (ex: LinkingException) {
            throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
        } catch (ex: CodeGenerationException) {
            echo("The backend failed to generate code.")
            throw ex
        }
    }

    private fun loadSources(swCtx: SoftwareContext, modulesToLoad: List<ConfigModuleDefinition>) {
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

        if (anyParseErrors) {
            throw PrintMessage(
                "Could not parse the source-code",
                statusCode = 1,
                printError = true,
            )
        }
    }

    private fun analyze(swCtx: SoftwareContext) {
        ProcessOnTheGoDiagnosis {
            if (it.severity > Diagnostic.Severity.CONSECUTIVE) {
                echo(it)
            }
        }.use { diagnosis ->
            reportInvalidInterfaces { swCtx.doSemanticAnalysis(diagnosis) }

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
    }

    private val diagnosticEchoCanvas = createBufferedMonospaceCanvas(MonospaceCanvas.RenderTargetInfo(8))
    private fun echo(diagnostic: Diagnostic) {
        diagnostic.render(diagnosticEchoCanvas)
        echo(diagnosticEchoCanvas.toMordantLines())
        diagnosticEchoCanvas.clear()
        echo()
    }
}

private val COMPILER_VERSION: String = TargetCommand::class.java.`package`?.implementationVersion ?: "unknown"

private fun Duration.format(): String {
    // there is no function that automatically chooses the right unit AND limits fractional digits
    // so we'll use toString() to pick the unit, and some regex magic to limit to 3 fractional digits, not rounding
    return toKotlinDuration().toString()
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
