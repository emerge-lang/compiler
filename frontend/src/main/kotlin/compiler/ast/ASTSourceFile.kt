package compiler.ast

import compiler.InternalCompilerError
import compiler.binding.BoundImportDeclaration
import compiler.binding.context.ModuleContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.SoftwareContext
import compiler.binding.context.SourceFile
import compiler.binding.context.SourceFileRootContext
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.incorrectPackageDeclaration
import compiler.diagnostic.variableDeclaredMoreThanOnce
import compiler.lexer.IdentifierToken
import compiler.lexer.LexerSourceFile
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

val DEFAULT_IMPORT_PACKAGES = listOf(
    EmergeConstants.CoreModule.NAME,
    EmergeConstants.StdModule.NAME,
)

/**
 * AST representation of a source file
 */
class ASTSourceFile(
    val lexerFile: LexerSourceFile,
) {
    val expectedPackageName = lexerFile.packageName

    var selfDeclaration: ASTPackageDeclaration? = null

    val imports: MutableList<AstImportDeclaration> = mutableListOf()

    val globalVariables: MutableList<VariableDeclaration> = mutableListOf()

    val functions: MutableList<FunctionDeclaration> = mutableListOf()

    val baseTypes: MutableList<BaseTypeDeclaration> = mutableListOf()

    val typeAliases: MutableList<AstTypeAlias> = mutableListOf()

    private var parseTimeDiagnosis = CollectingDiagnosis()
    fun addParseTimeReporting(diagnostic: Diagnostic) {
        parseTimeDiagnosis.add(diagnostic)
    }

    /**
     * Works by the same principle as [Bindable.bindTo]; but since binds to a [SoftwareContext] (rather than a
     * [CTContext]) this has its own signature.
     */
    fun bindTo(context: ModuleContext): SourceFile {
        selfDeclaration?.packageName?.let { declaredPackageName ->
            if (declaredPackageName.names.map { it.value } != expectedPackageName.components) {
                parseTimeDiagnosis.incorrectPackageDeclaration(declaredPackageName, expectedPackageName)
            }
        }

        val packageContext = context.softwareContext.getPackage(expectedPackageName)
            ?: throw InternalCompilerError("Cannot bind source file in $expectedPackageName because its module hasn't been registered with the software-context yet.")
        val declaredPackage = selfDeclaration?.packageName?.names?.map(IdentifierToken::value)?.let(CanonicalElementName::Package) ?: expectedPackageName
        val fileContext = SourceFileRootContext(packageContext, declaredPackage)

        bindImportsInto(fileContext)
        typeAliases.forEach(fileContext::addTypeAlias)
        bindFunctionsInto(fileContext)
        bindBaseTypesInto(fileContext)
        bindVariablesInto(fileContext, parseTimeDiagnosis)

        return SourceFile(
            lexerFile,
            fileContext,
            parseTimeDiagnosis
        )
    }

    private fun bindImportsInto(fileContext: SourceFileRootContext) {
        imports.forEach(fileContext::addImport)

        val defaultImportLocation = selfDeclaration?.declaredAt?.deriveGenerated()
            ?: Span(lexerFile, 1u, 1u, 1u, 1u, true)
        val defaultImports = DEFAULT_IMPORT_PACKAGES
            .map { pkgName ->
                AstImportDeclaration(
                    defaultImportLocation,
                    pkgName.components.map(::IdentifierToken),
                    listOf(IdentifierToken(BoundImportDeclaration.WILDCARD_SYMBOL)),
                )
            }

        for (defaultImport in defaultImports) {
            if (imports.any { it == defaultImport }) {
                continue
            }
            fileContext.addImport(defaultImport)
        }
    }

    private fun bindFunctionsInto(fileContext: SourceFileRootContext) {
        functions.forEach { fnDecl ->
            fileContext.addFunction(fnDecl.bindToAsTopLevel(fileContext))
        }
    }

    private fun bindBaseTypesInto(fileContext: SourceFileRootContext) {
        baseTypes.forEach(fileContext::addBaseType)
    }

    private fun bindVariablesInto(fileContext: SourceFileRootContext, diagnosis: Diagnosis) {
        val initializerContext = MutableExecutionScopedCTContext.functionRootIn(fileContext)

        for (baseType in baseTypes) {
            for (variable in baseType.synthesizedCode(fileContext.packageName).flatMap { it.fileLevelVariables }) {
                fileContext.addVariable(variable.bindToAsGlobalVariable(fileContext, initializerContext))
            }
        }

        for (globalVariable in globalVariables) {
            // check double declare
            val existingVariable = fileContext.resolveVariable(globalVariable.name.value, true)
            if (existingVariable == null || existingVariable.declaration === globalVariable) {
                fileContext.addVariable(globalVariable.bindToAsGlobalVariable(fileContext, initializerContext))
            }
            else {
                // variable double-declared
                diagnosis.variableDeclaredMoreThanOnce(existingVariable.declaration, globalVariable)
            }
        }
    }
}