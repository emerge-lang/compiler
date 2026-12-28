package compiler.binding

import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.InferredExportedTypeDiagnostic
import compiler.ast.AstVisibility
import compiler.ast.DEFAULT_IMPORT_PACKAGES
import compiler.binding.basetype.BoundBaseType
import compiler.binding.context.CTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.elementNotAccessible
import compiler.diagnostic.missingModuleDependency
import compiler.diagnostic.visibilityShadowed
import compiler.diagnostic.visibilityTooBroad
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.LexerSourceFile
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

sealed class BoundVisibility : SemanticallyAnalyzable {
    protected abstract val context: CTContext
    abstract val astNode: AstVisibility

    /**
     * Validate whether an element with `this` visibility is accessible from
     * the given location ([accessAt]). [subject] is not inspected, only forwarded
     * to any [Diagnostic]s generated.
     *
     * **WARNING:** You very likely do not want to use this method, but [DefinitionWithVisibility.validateAccessFrom]
     * instead.
     */
    abstract fun validateAccessFrom(accessAt: Span, subject: DefinitionWithVisibility, diagnosis: Diagnosis)

    abstract fun isStrictlyBroaderThan(other: BoundVisibility): Boolean
    abstract fun isPossiblyBroaderThan(other: BoundVisibility): Boolean

    abstract fun withAstNode(newNode: AstVisibility): BoundVisibility

    /**
     * The base types declared within the boundary of this visibility, if the compiler sees the code of all of them;
     * `null` if code that the compiler doesn't see can declare base types within this boundary (e.g. other modules
     * for [ExportedScope]). Because a subtype can't be more visible than its supertype, this is a superset of all
     * the subtypes of a base type with `this` visibility.
     */
    abstract val baseTypesWithinBoundary: Sequence<BoundBaseType>?

    fun coerceAtMost(other: BoundVisibility): BoundVisibility {
        if (this.isPossiblyBroaderThan(other)) {
            return other.withAstNode(this.astNode)
        }

        return this
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit

    /**
     * Assuming `this` visibility appears on [element], validates.
     */
    open fun validateOnElement(element: DefinitionWithVisibility, diagnosis: Diagnosis) {
        if (this.isStrictlyBroaderThan(context.visibility)) {
            diagnosis.visibilityShadowed(element, context.visibility)
        }
    }

    class FileScope(override val context: CTContext, override val astNode: AstVisibility) : BoundVisibility() {
        val lexerFile: LexerSourceFile get() = context.sourceFile.lexerFile
        override fun validateAccessFrom(accessAt: Span, subject: DefinitionWithVisibility, diagnosis: Diagnosis) {
            if (lexerFile != accessAt.sourceFile) {
                diagnosis.elementNotAccessible(subject, this, accessAt)
            }
        }

        override fun isStrictlyBroaderThan(other: BoundVisibility) = false

        override val baseTypesWithinBoundary: Sequence<BoundBaseType> get() = context.sourceFile.context.types.asSequence()

        override fun isPossiblyBroaderThan(other: BoundVisibility) = when(other) {
            is FileScope -> this.lexerFile != other.lexerFile
            else -> false
        }

        override fun withAstNode(newNode: AstVisibility): BoundVisibility {
            return FileScope(context, newNode)
        }

        override fun toString() = "private in file $lexerFile"

        override fun equals(other: Any?): Boolean {
            if (this === other) return true
            if (other !is FileScope) return false

            if (lexerFile != other.lexerFile) return false

            return true
        }

        override fun hashCode(): Int {
            var result = javaClass.hashCode()
            result = 31 * result + lexerFile.hashCode()
            return result
        }
    }

    class PackageScope(
        override val context: CTContext,
        val packageName: CanonicalElementName.Package,
        override val astNode: AstVisibility,
        val isDefault: Boolean,
    ) : BoundVisibility() {
        override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
            val owningModule = context.moduleContext.moduleName
            if (!isWithinOwningModule) {
                diagnosis.visibilityTooBroad(owningModule, this)
            }
        }

        private val isWithinOwningModule: Boolean get() = context.moduleContext.moduleName.containsOrEquals(packageName)

        override val baseTypesWithinBoundary: Sequence<BoundBaseType>? get() {
            if (!isWithinOwningModule) {
                return null
            }

            return context.moduleContext.sourceFiles.asSequence()
                .filter { packageName.containsOrEquals(it.context.packageName) }
                .flatMap { it.context.types }
        }

        override fun validateAccessFrom(accessAt: Span, subject: DefinitionWithVisibility, diagnosis: Diagnosis) {
            if (packageName.containsOrEquals(accessAt.sourceFile.packageName)) {
                validateCrossModuleAccess(context, accessAt, subject, diagnosis)
            } else {
                diagnosis.elementNotAccessible(subject, this, accessAt)
            }
        }

        override fun validateOnElement(element: DefinitionWithVisibility, diagnosis: Diagnosis) {
            if (isDefault) {
                return
            }

            return super.validateOnElement(element, diagnosis)
        }

        override fun isStrictlyBroaderThan(other: BoundVisibility) = when(other) {
            is FileScope -> true
            is PackageScope -> packageName != other.packageName && packageName.containsOrEquals(other.packageName)
            is ExportedScope -> false
        }

        override fun isPossiblyBroaderThan(other: BoundVisibility) = when(other) {
            is FileScope -> true
            is PackageScope -> !(packageName.containsOrEquals(other.packageName))
            is ExportedScope -> false
        }

        override fun withAstNode(newNode: AstVisibility): BoundVisibility {
            return PackageScope(context, packageName, newNode, isDefault)
        }

        override fun toString() = "internal to package $packageName"

        override fun equals(other: Any?): Boolean {
            if (this === other) return true
            if (other !is PackageScope) return false

            if (packageName != other.packageName) return false

            return true
        }

        override fun hashCode(): Int {
            var result = javaClass.hashCode()
            result = 31 * result + packageName.hashCode()
            return result
        }
    }

    class ExportedScope(
        override val context: CTContext,
        override val astNode: AstVisibility,
    ) : BoundVisibility() {
        override fun validateAccessFrom(accessAt: Span, subject: DefinitionWithVisibility, diagnosis: Diagnosis) {
            validateCrossModuleAccess(context, accessAt, subject, diagnosis)
        }

        override fun isStrictlyBroaderThan(other: BoundVisibility) = when (other) {
            is ExportedScope -> false
            else -> true
        }

        override val baseTypesWithinBoundary: Sequence<BoundBaseType>? get() = null

        override fun isPossiblyBroaderThan(other: BoundVisibility) = when (other) {
            is ExportedScope -> false
            else -> true
        }

        override fun withAstNode(newNode: AstVisibility): BoundVisibility {
            return ExportedScope(context, astNode)
        }

        override fun toString() = "exported"

        override fun equals(other: Any?): Boolean {
            if (this === other) return true
            if (other !is ExportedScope) return false

            return true
        }

        override fun hashCode(): Int {
            return javaClass.hashCode()
        }
    }

    companion object {
        fun default(context: CTContext): BoundVisibility {
            return PackageScope(context, context.moduleContext.moduleName, AstVisibility.Module(KeywordToken(Keyword.MODULE)), true)
        }
    }
}

/**
 * To be called on declarations that don't state their type: warns if other modules can see [element].
 * @param visibility as declared on [element]
 * @param memberOf the type that [element] is a member of, null if it is on the top level
 */
fun warnIfInferredTypeIsExported(
    visibility: BoundVisibility,
    memberOf: BoundBaseType?,
    element: DefinitionWithVisibility,
    inferredType: BoundTypeReference?,
    declaredAt: Span,
    diagnosis: Diagnosis,
) {
    if (visibility !is BoundVisibility.ExportedScope || (memberOf != null && memberOf.visibility !is BoundVisibility.ExportedScope)) {
        return
    }
    if (declaredAt.generated || inferredType == null || inferredType.isErroneous) {
        return
    }

    diagnosis.add(InferredExportedTypeDiagnostic(element, inferredType, declaredAt))
}

private fun validateCrossModuleAccess(contextOfAccessedElement: CTContext, accessAt: Span, subject: DefinitionWithVisibility, diagnosis: Diagnosis) {
    val moduleOfAccessedElement = contextOfAccessedElement.moduleContext
    val moduleOfAccess = contextOfAccessedElement.swCtx.getModuleOfPackage(accessAt.sourceFile.packageName)
    if (moduleOfAccess == moduleOfAccessedElement) {
        return
    }

    // always allow accessing emerge.std and emerge.core
    if (moduleOfAccessedElement.moduleName in DEFAULT_IMPORT_PACKAGES || DEFAULT_IMPORT_PACKAGES.any { it.containsOrEquals(moduleOfAccessedElement.moduleName) }) {
        return
    }

    // always allow accessing emerge.platform
    if (EmergeConstants.PlatformModule.NAME.containsOrEquals(moduleOfAccessedElement.moduleName)) {
        return
    }

    if (moduleOfAccessedElement.moduleName in moduleOfAccess.explicitlyDependsOnModules) {
        return
    }

    diagnosis.missingModuleDependency(subject, accessAt, moduleOfAccessedElement.moduleName, moduleOfAccess.moduleName)
}