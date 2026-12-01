package compiler.binding

import compiler.ast.AstTypeAlias
import compiler.ast.type.AstSimpleTypeReference
import compiler.binding.context.CTContext
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.TypeUseSite
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.IllegalTypeAliasDiagnostic
import compiler.lexer.Span

class BoundTypeAlias(
    val context: CTContext,
    val declaration: AstTypeAlias,
    override val visibility: BoundVisibility,
) : SemanticallyAnalyzable, DefinitionWithVisibility {
    val simpleName: String = declaration.name.value

    private var resolving = false
    private var _resolvedType: BoundTypeReference? = null

    /** whether resolving the aliased type needed the alias itself */
    var isCyclic = false
        private set

    /** the type this alias stands for; `null` if asked for while resolving it, see [isCyclic] */
    val resolvedType: BoundTypeReference? get() {
        _resolvedType?.let { return it }
        if (resolving) {
            isCyclic = true
            return null
        }
        resolving = true
        try {
            return context.resolveType(declaration.aliasedType).also { _resolvedType = it }
        } finally {
            resolving = false
        }
    }

    /**
     * Reports why [reference] does not resolve to this alias' type: type arguments on it, it is cyclic,
     * or it isn't accessible where [reference] is.
     */
    fun validateUnresolvableReference(reference: AstSimpleTypeReference, diagnosis: Diagnosis) {
        val span = reference.span ?: Span.UNKNOWN
        if (!reference.arguments.isNullOrEmpty()) {
            diagnosis.add(IllegalTypeAliasDiagnostic("typealias $simpleName takes no type arguments", span))
        } else if (isCyclic) {
            diagnosis.add(IllegalTypeAliasDiagnostic("typealias $simpleName refers to itself", span))
        } else {
            validateAccessFrom(span, diagnosis)
        }
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        visibility.semanticAnalysisPhase1(diagnosis)
        val type = resolvedType
        if (isCyclic) {
            diagnosis.add(IllegalTypeAliasDiagnostic("typealias $simpleName refers to itself", declaration.name.span))
        }
        type?.validate(TypeUseSite.Irrelevant(declaration.aliasedType.span, this), diagnosis)
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        visibility.semanticAnalysisPhase2(diagnosis)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        visibility.semanticAnalysisPhase3(diagnosis)
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        visibility.validateAccessFrom(location, this, diagnosis)
    }

    /** whether a reference to this alias at [location] is allowed */
    fun isAccessibleFrom(location: Span): Boolean {
        val probe = CollectingDiagnosis()
        validateAccessFrom(location, probe)
        return probe.nErrors == 0uL
    }

    override fun toStringForErrorMessage() = "typealias $simpleName"
}
