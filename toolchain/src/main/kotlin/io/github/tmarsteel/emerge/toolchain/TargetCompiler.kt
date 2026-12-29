package io.github.tmarsteel.emerge.toolchain

import io.github.tmarsteel.emerge.backend.api.TargetOptions
import compiler.moduleinterface.InvalidModuleInterfaceException
import compiler.moduleinterface.ModuleInterface
import compiler.moduleinterface.ModuleInterfaceWriter
import java.nio.file.Path
import kotlin.io.path.createParentDirectories
import kotlin.io.path.deleteIfExists
import kotlin.io.path.isRegularFile
import kotlin.io.path.writeBytes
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
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.toolchain.config.ToolchainConfig
import java.io.Closeable
import java.time.Clock
import java.time.Duration
import kotlin.time.toKotlinDuration

/**
 * Compiles and links for one target. Doesn't decide what has to be compiled, nor where the files are.
 */
class TargetCompiler(
    private val toolchainConfig: ToolchainConfig,
    private val target: EmergeBackend<*>,
    /** prints to the standard output */
    private val echo: (Any) -> Unit,
) {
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

    fun echoElapsedTimes() {
        echo("----------")
        for ((name, duration) in phases) {
            echo("$name: ${duration.format()}")
        }
        echo("total time: ${Duration.between(startedAt, clock.instant()).format()}")
    }

    @Suppress("UNCHECKED_CAST")
    private val typeunsafeTarget get() = target as EmergeBackend<in Any>
    private val toolchainConfigForBackend: Any get() = toolchainConfig.backendConfigs[target]
        ?: abort("Missing toolchain configuration for target ${target.targetName}")

    /** the modules that are part of every program, see [CompilationUnit.Builtins] */
    val builtinModules: List<ConfigModuleDefinition> by lazy {
        val coreModule = ConfigModuleDefinition(EmergeConstants.CoreModule.NAME, toolchainConfig.frontend.coreModuleSources)
        val stdModule = ConfigModuleDefinition(EmergeConstants.StdModule.NAME, toolchainConfig.frontend.stdModuleSources, uses = setOf(coreModule.name))
        listOf(coreModule, stdModule) + typeunsafeTarget.getTargetSpecificModules(toolchainConfigForBackend)
    }

    val builtinsUnit: CompilationUnit by lazy { CompilationUnit.Builtins(builtinModules.map { it.name }.toSet()) }

    /**
     * @return the names of the [modules], in the order in which their global variables get initialized: after those of the
     * modules that they depend on.
     */
    fun sortByInitializationOrder(modules: List<ModuleInterface.Module>): List<CanonicalElementName.Package> {
        val sorted = try {
            modules.sortedTopologically { module, dependency ->
                dependency.name in module.uses
                    || dependency.name in ConfigModuleDefinition.getImplicitlyUsedModules(module.name)
                    // the builtin modules use the platform module, too; but it in turn depends on them, so there is no
                    // such order for these
                    || (dependency.name == EmergeConstants.PlatformModule.NAME && module.name !in builtinsUnit.modules)
            }
        }
        catch (ex: CircularDependencyException) {
            val name = (ex.involvedElement as ModuleInterface.Module).name
            abort("There is a circular dependency between some modules; involved module: $name")
        }
        return sorted.map { it.name }
    }

    /**
     * Compiles [unit].
     * @param modulesToLoad the modules to load the source code of: the ones in the [unit]
     * @param dependencies all other modules that these depend on
     * @param interfaceFiles where to write the interface of the [unit]
     * @return the [CompiledModuleFiles.locationsFile]s of the [dependencies] that had no influence on the results
     */
    fun compile(
        unit: CompilationUnit,
        modulesToLoad: List<ConfigModuleDefinition>,
        options: TargetOptions,
        objectFile: Path,
        dependencies: List<CompiledModuleFiles> = emptyList(),
        interfaceFiles: CompiledModuleFiles? = null,
    ): List<Path> {
        objectFile.createParentDirectories()
        // should compiling fail, nothing must be compiled against the outdated one
        interfaceFiles?.interfaceFile?.deleteIfExists()

        val swCtx = SoftwareContext(unit.entrypointModule)
        val interfaces = if (dependencies.isEmpty()) emptyList() else {
            measurePhase("loading interfaces") { loadInterfaces(swCtx, dependencies, modulesToLoad) }
        }
        measurePhase("lexical analysis") { loadSources(swCtx, modulesToLoad) }
        measurePhase("semantic analysis") { analyze(swCtx) }
        val irSwCtx = swCtx.toBackendIr()
        measurePhase("backend") {
            runBackend { typeunsafeTarget.compile(toolchainConfigForBackend, options, irSwCtx, unit, objectFile) }
        }
        if (interfaceFiles != null) {
            measurePhase("writing the interface") {
                val written = ModuleInterfaceWriter.write(
                    unit.modules.map(swCtx::getRegisteredModule),
                    COMPILER_VERSION,
                    includeAll = unit is CompilationUnit.Builtins,
                )
                interfaceFiles.locationsFile.writeBytes(written.locationsFile)
                // last, so that all the files are complete if this one exists
                interfaceFiles.interfaceFile.writeBytes(written.interfaceFile)
            }
        }

        return dependencies.zip(interfaces)
            .filterNot { (_, loaded) -> loaded.isLocationsFileUsed }
            .map { (dependency, _) -> dependency.locationsFile }
    }

    private fun loadInterfaces(swCtx: SoftwareContext, dependencies: List<CompiledModuleFiles>, modulesToCompile: List<ConfigModuleDefinition>): List<ModuleInterface> {
        checkNoneMissing(dependencies.map { it.interfaceFile })
        val interfaces = reportInvalidInterfaces {
            dependencies.map { ModuleInterface.read(it.interfaceFile, it.locationsFile, COMPILER_VERSION) }
        }
        checkIsComplete(interfaces.flatMap { it.modules } + modulesToCompile.map { ModuleInterface.Module(it.name, it.uses) })
        interfaces.forEach(swCtx::registerModules)
        return interfaces
    }

    /** @param files interface files, or object files next to them */
    fun checkNoneMissing(files: List<Path>) {
        val missing = files.filterNot { it.isRegularFile() }
        if (missing.isNotEmpty()) {
            abort(missing.joinToString(
                prefix = "Some modules have to be compiled first:\n",
                transform = { "  $it is missing" },
                separator = "\n",
            ))
        }
    }

    /** @param modules all the ones known, be it from an interface file or from source code */
    fun checkIsComplete(modules: List<ModuleInterface.Module>) {
        val names = HashSet<CanonicalElementName.Package>()
        modules.firstOrNull { !names.add(it.name) }?.let {
            abort("The module ${it.name} is given more than once")
        }
        if (EmergeConstants.CoreModule.NAME !in names) {
            abort("The interface of the builtin modules is missing; compile them with compile-module --builtins, and add the resulting ${CompiledModuleFiles.INTERFACE_FILE_EXTENSION} file")
        }
        for (module in modules) {
            val missing = module.uses.filter { it !in names }
            if (missing.isNotEmpty()) {
                abort("The module ${module.name} uses ${missing.joinToString()}, but there is no interface file for that")
            }
        }
    }

    private fun abort(message: String): Nothing = throw CompilationAbortedException(message)

    fun <T> reportInvalidInterfaces(action: () -> T): T = try {
        action()
    } catch (ex: InvalidModuleInterfaceException) {
        abort(ex.message!!)
    }

    /**
     * Determines which module starts the program, and assures that it can.
     * @param modules all the modules of the program, be it from interface files or from source code
     * @param entrypointModule the module meant to start the program; null to leave that to the only module that has a
     * main function
     */
    fun determineEntrypoint(modules: List<ModuleInterface.Module>, entrypointModule: CanonicalElementName.Package?): CanonicalElementName.Package {
        val modulesWithMain = modules.filter { it.hasMainFunction }
        val entrypoint = entrypointModule ?: when (modulesWithMain.size) {
            0 -> abort("None of the modules has a main function")
            1 -> return modulesWithMain.single().name
            else -> abort(
                "Found multiple main functions, in the modules ${modulesWithMain.map { it.name }.joinToString()}. " +
                    "Name the module that starts the program as the entrypoint module"
            )
        }

        if (modulesWithMain.none { it.name == entrypoint }) {
            if (modules.none { it.name == entrypoint }) {
                abort("The entrypoint module $entrypoint is not among the modules of the program")
            }
            abort("The module $entrypoint is meant to start the program, but it has no main function")
        }
        return entrypoint
    }

    fun link(
        objectFiles: List<Path>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
        entrypointModule: CanonicalElementName.Package,
        options: TargetOptions,
        executableFile: Path,
    ) {
        executableFile.createParentDirectories()
        measurePhase("linking") {
            runBackend {
                typeunsafeTarget.link(toolchainConfigForBackend, options, objectFiles, modulesInInitializationOrder, entrypointModule, executableFile)
            }
        }
    }

    private fun runBackend(action: () -> Unit) {
        try {
            action()
        } catch (ex: IntrinsicsNotImplementedException) {
            // not a bug in the compiler, so the stack trace is of no use
            abort(ex.message!!)
        } catch (ex: LinkingException) {
            abort(ex.message!!)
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
            SourceSet.load(moduleRef.sourceDirectory.toAbsolutePath().normalize(), moduleRef.name, loadingDiagnosis, reportedPath = moduleRef.sourceDirectory)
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
            abort("Could not parse the source-code")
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
                abort("The provided program is not valid")
            }
        }
    }

    private val diagnosticEchoCanvas = createBufferedMonospaceCanvas(MonospaceCanvas.RenderTargetInfo(8))
    private fun echo(diagnostic: Diagnostic) {
        diagnostic.render(diagnosticEchoCanvas)
        echo(diagnosticEchoCanvas.toMordantLines())
        diagnosticEchoCanvas.clear()
        echo("")
    }
}

/** The reason is in the message, or was printed before */
class CompilationAbortedException(message: String) : RuntimeException(message)

internal fun Duration.format(): String {
    // there is no function that automatically chooses the right unit AND limits fractional digits
    // so we'll use toString() to pick the unit, and some regex magic to limit to 3 fractional digits, not rounding
    return toKotlinDuration().toString()
        .replace(Regex("(?<=\\.\\d{3})\\d+"), "")
        .replace(".000", "")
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
