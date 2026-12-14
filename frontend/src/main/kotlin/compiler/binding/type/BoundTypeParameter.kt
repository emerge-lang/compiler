package compiler.binding.type

import compiler.ast.type.TypeVariance
import compiler.diagnostic.MutabilityParameterMisuseDiagnostic
import compiler.InternalCompilerError
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstUnionType
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeParameter
import compiler.ast.type.TypeReference
import compiler.ast.type.isDeclaredOwn
import compiler.binding.BoundVisibility
import compiler.binding.DefinitionWithVisibility
import compiler.binding.SemanticallyAnalyzable
import compiler.binding.context.CTContext
import compiler.binding.context.MutableCTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.ownTypeParameterBound
import compiler.diagnostic.typeParameterBoundedByItself
import compiler.diagnostic.typeParameterNameConflict
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType

data class BoundTypeParameter(
    val astNode: TypeParameter,
    val context: CTContext,
) : SemanticallyAnalyzable, DefinitionWithVisibility {
    val name: String = astNode.name.value

    /** see [TypeParameter.isMutabilityParameter] */
    val isMutabilityParameter: Boolean = astNode.isMutabilityParameter
    override val visibility: BoundVisibility = context.visibility

    /**
     * Available after [semanticAnalysisPhase1]. If the bound references another [compiler.binding.type.BoundTypeParameter]
     * from the same function, that will be a [GenericTypeReference] that eventually resolves to that [compiler.binding.type.BoundTypeParameter].
     */
    val bound: BoundTypeReference by lazy {
        isResolvingBound = true
        try {
            astNode.bound
                ?.takeIf { selfReferenceAtTopOfBound == null }
                ?.let(modifiedContext::resolveType)
                ?: context.swCtx.getTopType(astNode.span)
        } finally {
            isResolvingBound = false
        }
    }

    /**
     * Whether [bound] is being resolved, so that references to this parameter in it (`T : Ord<in T?>`) can't ask for it
     */
    var isResolvingBound = false
        private set

    private val selfReferenceAtTopOfBound: TypeReference? by lazy {
        astNode.bound?.let(::findSelfReferenceAtTop)
    }

    private fun findSelfReferenceAtTop(ref: TypeReference): TypeReference? = when (ref) {
        is NamedTypeReference -> ref.takeIf { it.simpleName == name }
        is AstIntersectionType -> ref.components.firstNotNullOfOrNull(::findSelfReferenceAtTop)
        is AstUnionType -> ref.components.firstNotNullOfOrNull(::findSelfReferenceAtTop)
        else -> null
    }

    val modifiedContext: CTContext = MutableCTContext(context).also {
        it.addTypeParameter(this)
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        val preExistingType = context.resolveType(NamedTypeReference(name)).takeUnless { it is ErroneousType }
            // a type parameter of the base type takes its name in the functions without a receiver, too
            ?: context.resolveTypeParameterUnavailableWithoutReceiver(name)?.let { GenericTypeReference(NamedTypeReference(name), it) }
        preExistingType
            ?.let { preExistingType ->
                diagnosis.typeParameterNameConflict(preExistingType, this)
            }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        selfReferenceAtTopOfBound?.let { selfReference ->
            diagnosis.typeParameterBoundedByItself(astNode, selfReference)
        }
        if (astNode.bound?.isDeclaredOwn == true) {
            diagnosis.ownTypeParameterBound(this)
        }
        if (isMutabilityParameter && (astNode.variance != TypeVariance.UNSPECIFIED || astNode.bound != null)) {
            diagnosis.add(MutabilityParameterMisuseDiagnostic(
                "The mutability parameter ^$name can have neither a variance nor a bound; it stands for any of read, mut and const",
                astNode.span,
            ))
        }
        bound.validate(TypeUseSite.Irrelevant(astNode.name.span, this), diagnosis)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        throw InternalCompilerError("This should not ever matter")
    }

    override fun toStringForErrorMessage() = "type parameter $name"

    private val _backendIr by lazy { IrTypeParameterImpl(name, bound) }
    fun toBackendIr(): IrBaseType.Parameter = _backendIr

    override fun toString() = "$name : $bound"

    companion object {
        fun List<TypeParameter>.chain(context: CTContext): Pair<List<BoundTypeParameter>, CTContext> {
            var carry = context
            val boundParams = ArrayList<BoundTypeParameter>(size)
            for (parameter in this) {
                val bound = parameter.bindTo(carry)
                boundParams.add(bound)
                carry = bound.modifiedContext
            }

            return Pair(boundParams, carry)
        }
    }
}

private class IrTypeParameterImpl(
    override val name: String,
    givenBound: BoundTypeReference,
) : IrBaseType.Parameter {
    override val bound by lazy { givenBound.toBackendIr() }
}