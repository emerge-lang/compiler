package compiler.binding.context

import compiler.ast.ASTSourceFile
import compiler.binding.BoundTopLevelFunction
import compiler.binding.SeanHelper
import compiler.binding.SemanticallyAnalyzable
import compiler.diagnostic.Diagnosis
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrModule
import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * Bundles all source files of a single module.
 */
class ModuleContext(
    val moduleName: CanonicalElementName.Package,
    /** explicit dependencies of this module. Validating and supplying this is considered a task of the build tool, not the user. */
    val explicitlyDependsOnModules: Set<CanonicalElementName.Package>,
    val softwareContext: SoftwareContext,
    /** whether the source files are not from source code, but from a [compiler.moduleinterface.ModuleInterface] */
    val isCompiledElsewhere: Boolean = false,
) : SemanticallyAnalyzable {
    private val seanHelper = SeanHelper()

    /** keeps the order in which the files were added; the initialization order of global variables derives from it */
    private val _sourceFiles: MutableSet<SourceFile> = LinkedHashSet()
    val sourceFiles: Set<SourceFile> = _sourceFiles

    fun addSourceFile(sourceFile: ASTSourceFile): SourceFile {
        val bound = sourceFile.bindTo(this)
        addSourceFile(bound)
        return bound
    }

    fun addSourceFile(sourceFile: SourceFile) {
        seanHelper.requirePhase1NotDone()
        _sourceFiles.add(sourceFile)
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            _sourceFiles.forEach { it.semanticAnalysisPhase1(diagnosis) }
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            _sourceFiles.forEach { it.semanticAnalysisPhase2(diagnosis) }
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            _sourceFiles.forEach { it.semanticAnalysisPhase3(diagnosis) }
        }
    }

    val nonEmptyPackages: Sequence<PackageContext> get() = _sourceFiles
        .asSequence()
        .map { softwareContext.getPackage(it.context.packageName)!! }

    override fun toString() = moduleName.toString()

    /**
     * Whether a function named `main` is declared at the top level of this module and has code, so that the module can
     * start a program. Which module does is decided when linking, see
     * [io.github.tmarsteel.emerge.backend.api.EmergeBackend.link]. Available after the semantic analysis.
     */
    fun hasMainFunction(): Boolean = sourceFiles.any { file ->
        file.context.functions.any { it.name == BoundTopLevelFunction.MAIN_FUNCTION_NAME && it.backendImplementation == IrFunction.Implementation.EMERGE }
    }

    fun toBackendIr(): IrModule = IrModuleImpl(this)
}