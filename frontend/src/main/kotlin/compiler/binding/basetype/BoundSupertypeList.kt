package compiler.binding.basetype

import compiler.InternalCompilerError
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstUnionType
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.BoundMemberFunction
import compiler.binding.SeanHelper
import compiler.binding.SemanticallyAnalyzable
import compiler.binding.context.CTContext
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.PartialPreprocessedInheritanceTree
import compiler.binding.type.PreprocessedInheritanceTree
import compiler.binding.type.RootResolvedTypeReference
import compiler.binding.type.TypeUnification
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.duplicateSupertype
import compiler.diagnostic.illegalSupertype
import compiler.diagnostic.inconsistentTypeArgumentsOnDiamondInheritance
import compiler.diagnostic.mutabilityOnSupertype
import compiler.diagnostic.redundantMutabilityOnSupertype
import compiler.handleCyclicInvocation
import compiler.lexer.Span
import kotlinext.duplicatesBy

class BoundSupertypeList(
    val context: CTContext,
    val clauses: List<BoundSupertypeDeclaration>,
    getTypeDef: () -> BoundBaseType,
    /**
     * Set if the supertypes are declared as a union, which is illegal. [clauses] are then those of the first
     * component.
     */
    private val declaredUnion: AstUnionType? = null,
) : SemanticallyAnalyzable {
    private val typeDef by lazy(getTypeDef)

    private val seanHelper = SeanHelper()

    val span: Span = clauses.mapNotNull { it.astNode.span }.reduceOrNull(Span::rangeTo) ?: Span.UNKNOWN

    /** the base types that are being directly extended from **except `emerge.core.Any`!** */
    val directSuperBaseTypes: Set<BoundBaseType> by lazy {
        clauses
            .mapNotNull { it.resolvedReference?.baseType }
            .filter { it != context.swCtx.any }
            .toSet()
    }

    /** see [BoundBaseType.isConst] */
    val isConst: Boolean by lazy {
        if (clauses.any { it.astNode.mutability == TypeMutability.IMMUTABLE }) {
            return@lazy true
        }

        handleCyclicInvocation(
            context = this,
            action = { clauses.any { it.resolvedReference?.baseType?.isConst == true } },
            onCycle = { false /* cyclic inheritance is reported in phase 1 */ },
        )
    }

    /** whether any of the supertypes is `NonToken` or inherits from it, see [BoundBaseType.isDeclaredNonToken] */
    val inheritsNonToken: Boolean by lazy {
        handleCyclicInvocation(
            context = this,
            action = { clauses.any { it.resolvedReference?.baseType?.isDeclaredNonToken == true } },
            onCycle = { false /* cyclic inheritance is reported in phase 1 */ },
        )
    }

    /** whether any of the supertypes is a token type, see [BoundBaseType.isToken] */
    val inheritsToken: Boolean by lazy {
        handleCyclicInvocation(
            context = this,
            action = { clauses.any { it.resolvedReference?.baseType?.isToken == true } },
            onCycle = { false /* cyclic inheritance is reported in phase 1 */ },
        )
    }

    /**
     * initialized in [semanticAnalysisPhase1]
     */
    var preprocessedInheritanceTree: PreprocessedInheritanceTree by seanHelper.resultOfPhase1(allowReassignment = false)
        private set

    /**
     * initialized in [semanticAnalysisPhase1]
     */
    var hasUnresolvedSupertypes: Boolean by seanHelper.resultOfPhase1(allowReassignment = false)
        private set

    /**
     * For example, given:
     *
     *    interface A<T> {}
     *    interface B<E> : A<Array<E>> {}
     *    interface C<K> : B<K> {}
     *
     * when you call `C.getParameterizedSupertype(A)`, it will return `A<Array<K>>`.
     *
     * Combine this with [BoundTypeReference.instantiateAllParameters] and [RootResolvedTypeReference.inherentTypeBindings]
     * to determine e.g. that `C<S32>` is a subtype of `A<Array<S32>>`.
     *
     * @param superBaseType must be a supertype of `this` and must not be equal to `this`
     * @return a [TypeUnification] that maps type parameters in the namespace of [superBaseType] to the bindings it has
     * as a supertype of `this`.
     */
    fun getParameterizedSupertype(superBaseType: BoundBaseType): RootResolvedTypeReference {
        // getInheritanceChains breaks on Any because the implicit subtyping from Any isn't mentioned in superTypes.clauses
        if (superBaseType == context.swCtx.any) {
            return context.swCtx.any.getBoundReferenceAssertNoTypeParameters()
        }
        // like Any, NonToken is a supertype of classes that don't mention it
        if (superBaseType == context.swCtx.nonToken && superBaseType !in preprocessedInheritanceTree.parameterizedSupertypes) {
            return context.swCtx.nonToken.getBoundReferenceAssertNoTypeParameters()
        }

        return preprocessedInheritanceTree.parameterizedSupertypes[superBaseType]
            ?: throw InternalCompilerError("$superBaseType is not a supertype of $typeDef")
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            if (declaredUnion != null) {
                diagnosis.illegalSupertype(declaredUnion, "cannot inherit from a union type")
            }
            sean1BuildPreprocessedInheritanceTree(diagnosis)

            clauses
                .mapNotNull { it.resolvedReference }
                .duplicatesBy { it.baseType }
                .values
                .forEach { duped ->
                    diagnosis.duplicateSupertype(duped.first().asAstReference())
                }

            sean1ValidateMutabilities(diagnosis)

            inheritedMemberFunctions = clauses
                .asSequence()
                .filter { it !in preprocessedInheritanceTree.cycles }
                .mapNotNull { it.resolvedReference }
                .flatMap { supertype ->
                    supertype.memberFunctions
                        .asSequence()
                        .filter { it.declaresReceiver }
                        .flatMap { it.overloads }
                        .filter { it.isVirtual ?: false }
                        .map { InheritedBoundMemberFunction(it, typeDef, supertype) }
                        .onEach { it.semanticAnalysisPhase1(diagnosis) }
                        .filter { it.inheritancePreclusionReason == null }
                }
                .toList()
        }
    }

    private fun sean1ValidateMutabilities(diagnosis: Diagnosis) {
        val constBaseTypes = clauses.mapNotNull { it.resolvedReference?.baseType?.takeIf { baseType -> baseType.isConst } }
        var constDeclaredBefore = false
        for (clause in clauses) {
            val baseType = clause.resolvedReference?.baseType
            when (clause.astNode.mutability) {
                null -> {}
                TypeMutability.READONLY -> diagnosis.redundantMutabilityOnSupertype(clause.astNode, "supertypes are read by default")
                TypeMutability.MUTABLE,
                TypeMutability.OWN -> diagnosis.mutabilityOnSupertype(clause.astNode)
                TypeMutability.IMMUTABLE -> {
                    val otherConst = constBaseTypes.firstOrNull { it != baseType }
                    when {
                        baseType != null && baseType.isConst -> diagnosis.redundantMutabilityOnSupertype(clause.astNode, "${baseType.simpleName} is const already")
                        otherConst != null -> diagnosis.redundantMutabilityOnSupertype(clause.astNode, "${otherConst.simpleName} is const already")
                        constDeclaredBefore -> diagnosis.redundantMutabilityOnSupertype(clause.astNode, "another supertype is declared const already")
                    }
                    constDeclaredBefore = true
                }
            }
        }
    }

    private fun sean1BuildPreprocessedInheritanceTree(diagnosis: Diagnosis) {
        val partialTrees = ArrayList<PartialPreprocessedInheritanceTree>(clauses.size)
        val cycles = HashSet<BoundSupertypeDeclaration>()
        hasUnresolvedSupertypes = false
        for (clause in clauses) {
            clause.semanticAnalysisPhase1(diagnosis)
            val supertypeRef = clause.resolvedReference
            if (supertypeRef == null) {
                hasUnresolvedSupertypes = true
                continue
            }

            if (clause.isCyclic) {
                cycles.add(clause)
            } else {
                partialTrees.add(supertypeRef.baseType.superTypes.preprocessedInheritanceTree.translateForSubtype(supertypeRef))
            }
            partialTrees.add(PartialPreprocessedInheritanceTree.ofDirectSupertype(supertypeRef))
        }

        val tree = PartialPreprocessedInheritanceTree.merge(partialTrees, cycles)
        tree.inconsistentBindings.forEach { (baseTypeAndParam, inconsistentArgs) ->
            diagnosis.inconsistentTypeArgumentsOnDiamondInheritance(baseTypeAndParam.first, baseTypeAndParam.second, inconsistentArgs, span)
        }

        preprocessedInheritanceTree = tree
    }

    /**
     * initialized during [semanticAnalysisPhase2]. Will contain duplicates by [BoundMemberFunction.canonicalName]
     * and parameter count. This is because the overload-set level logic on a derived type also needs to account
     * for the additional [BoundMemberFunction]s in that derived type. So the merging of overloads happens in
     * [BoundBaseType].
     */
    lateinit var inheritedMemberFunctions: List<InheritedBoundMemberFunction>
        private set

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            clauses.forEach {
                it.semanticAnalysisPhase2(diagnosis)
            }

            inheritedMemberFunctions.forEach {
                it.semanticAnalysisPhase2(diagnosis)
            }
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            clauses.forEach { it.semanticAnalysisPhase3(diagnosis) }
            inheritedMemberFunctions.forEach { it.semanticAnalysisPhase3(diagnosis) }
        }
    }

    companion object {
        /**
         * @param supertype the supertypes as declared
         * @param additionalSupertypes supertypes the compiler adds, see [compiler.ast.SynthesizedBaseTypeCode]
         */
        fun bindSingleSupertype(
            supertype: TypeReference?,
            additionalSupertypes: List<AstSimpleTypeReference>,
            typeRootContext: CTContext,
            typeDefAccessor: () -> BoundBaseType,
        ): BoundSupertypeList {
            val astSupertypes = when (supertype) {
                is AstSimpleTypeReference -> listOf(supertype)
                is AstIntersectionType -> supertype.components
                is AstUnionType -> when (val first = supertype.components.first()) {
                    is AstSimpleTypeReference -> listOf(first)
                    is AstIntersectionType -> first.components
                    is AstUnionType -> throw InternalCompilerError("a union type is never a component of a union type")
                }
                null -> emptyList()
            }
            return BoundSupertypeList(
                typeRootContext,
                (astSupertypes + additionalSupertypes).map {
                    BoundSupertypeDeclaration(typeRootContext, typeDefAccessor, it)
                },
                typeDefAccessor,
                declaredUnion = supertype as? AstUnionType,
            )
        }
    }
}