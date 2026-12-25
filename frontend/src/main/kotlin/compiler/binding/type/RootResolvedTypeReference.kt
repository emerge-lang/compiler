package compiler.binding.type

import compiler.InternalCompilerError
import compiler.ast.type.*
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.diagnostic.*
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.*
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * A [TypeReference] where the root type is resolved
 */
class RootResolvedTypeReference private constructor(
    override val context: CTContext,
    val original: AstSimpleTypeReference?,
    private val modifiedSinceOriginal: Boolean,
    internal val explicitMutability: TypeMutability?,
    val baseType: BoundBaseType,
    val arguments: List<BoundTypeArgument>?,
    override val mutabilityParameter: BoundTypeReference? = null,
) : BoundTypeReference {
    override val isNullable = false
    // `^m X` can be used as anything that is assignable to all of `read X`, `mut X` and `const X`: as a `read X`
    override val mutability get() = if (baseType.isConst) TypeMutability.IMMUTABLE else if (mutabilityParameter != null) TypeMutability.READONLY else (explicitMutability ?: original?.mutability ?: TypeMutability.READONLY)
    override val assignmentMutability get() = if (baseType.isConst) TypeMutability.OWN else mutability
    override val simpleName = original?.simpleName ?: baseType.simpleName
    override val span = original?.span ?: (original as? NamedTypeReference)?.declaringNameToken?.span
    override val baseTypeOfLowerBound = baseType
    override val isNonNullableNothing get()= baseType == context.swCtx.nothing
    override val isPartiallyUnresolved get()= arguments?.any { it.isPartiallyUnresolved } == true

    override val mentionsTypeVariables: Boolean get() = mutabilityParameter is TypeVariable || arguments?.any { it.mentionsTypeVariables } == true
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = (mutabilityParameter as? TypeVariable)?.parameter == parameter || arguments?.any { it.mentionsTypeVariable(parameter) } == true
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = (mutabilityParameter as? GenericTypeReference)?.parameter == parameter || arguments?.any { it.mentionsTypeParameter(parameter) } == true
    override val mentionsTypeParameters: Boolean get() = mutabilityParameter is GenericTypeReference || arguments?.any { it.mentionsTypeParameters } == true
    override val isReadInAllInstantiations: Boolean get() = mutability == TypeMutability.READONLY
    override val isOrIntersectsGenericTypeReference: Boolean get() = false
    override val isErroneous get()= arguments?.any { it.isErroneous } ?: false
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>): Boolean {
        if (mutability == TypeMutability.IMMUTABLE) {
            return false
        }
        return !baseType.isNonToken || arguments?.any { it.mayBeTokenUnless(nonTokenParameters) } == true
    }

    override val inherentTypeBindings by lazy {
        val params = baseType.typeParameters ?: emptyList()
        TypeUnification.fromExplicit(params, params, arguments, span ?: Span.UNKNOWN)
    }

    constructor(
        context: CTContext,
        original: AstSimpleTypeReference,
        baseType: BoundBaseType,
        parameters: List<BoundTypeArgument>?
    ) : this(
        context,
        original,
        false,
        original.mutability,
        baseType,
        parameters,
    )

    constructor(context: CTContext, explicitMutability: TypeMutability, baseType: BoundBaseType, parameters: List<BoundTypeArgument>?) : this(
        context,
        null,
        false,
        explicitMutability,
        baseType,
        parameters,
    )

    override fun withMutability(mutability: TypeMutability?): RootResolvedTypeReference {
        val newMutability = if (baseType.isConst) TypeMutability.IMMUTABLE else mutability
        if (newMutability == this@RootResolvedTypeReference.mutability) {
            return this
        }

        return RootResolvedTypeReference(
            context,
            original,
            true,
            newMutability,
            baseType,
            arguments,
        )
    }

    override fun withMutabilityUnionedWith(mutability: TypeMutability?): RootResolvedTypeReference {
        val combinedMutability = mutability?.let { this.mutability.union(it) } ?: this.mutability
        if (combinedMutability == this.mutability) {
            return this
        }

        return RootResolvedTypeReference(
            context,
            original,
            true,
            combinedMutability,
            baseType,
            arguments,
        )
    }

    override fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference {
        val limitedMutability = mutability.limitedTo(limitToMutability)
        if (limitedMutability == this.mutability) {
            return this
        }

        return RootResolvedTypeReference(
            context,
            original,
            true,
            limitedMutability,
            baseType,
            arguments,
        )
    }

    // only the object itself: what is read from it is limited through it in turn
    override fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference {
        val parameter = carrier.mutabilityParameter ?: return withMutabilityLimitedTo(carrier.mutability)
        return if (mutability == TypeMutability.MUTABLE || mutability == TypeMutability.OWN) withMutabilityParameter(parameter) else this
    }

    override fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference {
        return mapArguments { it.type.withParametersLimitedThrough(parameters, carrier) }
    }

    /** maps the type arguments, except those for mutability parameters */
    private inline fun mapArguments(transform: (BoundTypeArgument) -> BoundTypeReference): RootResolvedTypeReference {
        val arguments = arguments ?: return this
        var changed = false
        val mapped = arguments.mapIndexed { index, argument ->
            if (baseType.typeParameters?.getOrNull(index)?.isMutabilityParameter == true) {
                return@mapIndexed argument
            }
            val newType = transform(argument)
            if (newType === argument.type) {
                argument
            } else {
                changed = true
                BoundTypeArgument(argument.context, argument.astNode, argument.variance, newType)
            }
        }
        if (!changed) {
            return this
        }
        return RootResolvedTypeReference(context, original, true, explicitMutability, baseType, mapped, mutabilityParameter)
    }

    override fun withTypeArgumentsLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference = mapArguments { argument ->
        // nothing is read through an in one; a referred object keeps its mutability, whoever reads it
        if (argument.variance == TypeVariance.IN || argument.ownership == SlotOwnership.REF) argument.type else argument.type.limitedAsTypeArgument(limitToMutability)
    }

    override fun isDeeplyConst(mayBeRead: Boolean, typeArgumentsMayBeRead: Boolean): Boolean {
        val mutabilityIsFine = mutability == TypeMutability.IMMUTABLE || (mayBeRead && mutability == TypeMutability.READONLY)
        return mutabilityIsFine && (arguments ?: emptyList()).all { it.isDeeplyConst(typeArgumentsMayBeRead, typeArgumentsMayBeRead) }
    }

    override fun holdsOnlyConst(): Boolean {
        return baseType.isConst || (baseType == context.swCtx.array && arguments?.singleOrNull()?.isDeeplyConst() == true)
    }

    override fun isTokenByBaseType(): Boolean = !baseType.isNonToken && mutability != TypeMutability.IMMUTABLE

    // an owned object is read with no more mutability than its holder has, a referred one with its own; the
    // ownership of a type parameter is that of what it is bound to
    override val canChangeThrough: Boolean get() = (mutability != TypeMutability.READONLY && mutability != TypeMutability.IMMUTABLE)
        || (arguments ?: emptyList()).any { argument ->
            argument.variance != TypeVariance.IN
                && argument.type.canChangeThrough
                && (argument.ownership != SlotOwnership.OWNED || argument.type.isOrIntersectsGenericTypeReference || argument.type.withMutability(TypeMutability.READONLY).canChangeThrough)
        }

    // the runtime knows the mutability of a type argument, not whether the object owns what it holds; what it owns is
    // read through it with no more mutability than it has, what it refers to keeps the mutability of the type argument
    override fun firstTypeArgumentNotCheckableAtRuntime(): BoundTypeReference? = (arguments ?: emptyList()).asSequence()
        .filter { it.variance != TypeVariance.IN && it.astNode !is AstWildcardTypeArgument }
        .firstNotNullOfOrNull { argument ->
            val argumentType = argument.type
            val nonNullable = (argumentType as? NullableTypeReference)?.nested ?: argumentType
            val itselfIsCheckable = argument.ownership == SlotOwnership.OWNED || nonNullable !is RootResolvedTypeReference || nonNullable.baseType.isConst || nonNullable.mutability == TypeMutability.READONLY || nonNullable.mutability == TypeMutability.IMMUTABLE
            if (itselfIsCheckable) argumentType.firstTypeArgumentNotCheckableAtRuntime() else argumentType
        }

    override fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference {
        if (nullability == TypeReference.Nullability.NULLABLE) {
            return NullableTypeReference(this)
        }
        return this
    }

    override fun withMutabilityParameter(parameter: BoundTypeReference): RootResolvedTypeReference {
        if (baseType.isConst) {
            return this
        }
        parameter.carriedMutability?.let { carriedMutability ->
            // the carrier of a mutability, see BoundTypeReference.mutabilityCarrier
            return withMutability(carriedMutability)
        }
        return RootResolvedTypeReference(context, original, true, null, baseType, arguments, parameter)
    }

    override fun defaultMutabilityTo(mutability: TypeMutability?): RootResolvedTypeReference {
        if (mutability == null || original?.mutability != null || explicitMutability != null || mutabilityParameter != null) {
            return this
        }

        return RootResolvedTypeReference(
            context,
            original,
            true,
            mutability,
            baseType,
            arguments,
        )
    }

    override fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        validateMutabilityParameters(forUsage, diagnosis)
        arguments?.forEach { it.validate(forUsage.deriveIrrelevant(), diagnosis) }
        inherentTypeBindings.diagnostics.forEach(diagnosis::add)
        baseType.validateAccessFrom(forUsage.usageLocation, diagnosis)
        if (baseType.isToken && !baseType.isConst && mutability == TypeMutability.IMMUTABLE) {
            // a token type that is declared const is reported on its declaration
            diagnosis.constTokenReference(baseType, span ?: forUsage.usageLocation)
        }
        forUsage.exposedBy?.let { exposer ->
            if (exposer.visibility.isPossiblyBroaderThan(baseType.visibility)) {
                diagnosis.hiddenTypeExposed(baseType, exposer, span ?: Span.UNKNOWN)
            }
        }
    }

    /**
     * A mutability parameter (`^m`) is written in the place of a mutability and takes a mutability as its type
     * argument; a type parameter takes a type.
     */
    private fun validateMutabilityParameters(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        val writtenMutabilityParameter = (original as? NamedTypeReference)?.mutabilityParameter
        if (writtenMutabilityParameter != null && mutabilityParameter == null && !baseType.isConst) {
            diagnosis.add(MutabilityParameterMisuseDiagnostic("There is no mutability parameter ^${writtenMutabilityParameter.value} here", writtenMutabilityParameter.span))
        }
        val parameters = baseType.typeParameters ?: return
        arguments?.zip(parameters)?.forEach { (argument, parameter) ->
            val node = argument.astNode
            val reportAt = node.span ?: span ?: forUsage.usageLocation
            when {
                parameter.isMutabilityParameter && node !is AstMutabilityTypeArgument -> diagnosis.add(MutabilityParameterMisuseDiagnostic(
                    "^${parameter.name} is a mutability parameter of ${baseType.simpleName}; its type argument is a mutability, e.g. mut",
                    reportAt,
                ))
                !parameter.isMutabilityParameter && node is AstMutabilityTypeArgument -> diagnosis.add(MutabilityParameterMisuseDiagnostic(
                    "${parameter.name} is a type parameter of ${baseType.simpleName}; its type argument is a type, not a mutability",
                    reportAt,
                ))
                node is AstMutabilityTypeArgument && node.mutabilityParameter != null && argument.type.mutabilityParameter == null -> diagnosis.add(MutabilityParameterMisuseDiagnostic(
                    "There is no mutability parameter ^${node.mutabilityParameter.value} here",
                    node.mutabilityParameter.span,
                ))
            }
        }
    }

    override fun possibleRuntimeTypes(): PossibleRuntimeTypes = baseType.possibleRuntimeTypes

    override fun subtypeCheckWithRequiresOnlyBaseType(typeOfValue: BoundTypeReference?): Boolean {
        if (!arguments.isNullOrEmpty()) {
            return false
        }

        // if the type of the value is a type parameter, this is the mutability of its bound, and the mutability of the
        // type argument is assignable wherever that is
        val mutabilityOfValue = typeOfValue?.mutability ?: TypeMutability.READONLY
        if (!isOfConstClass && !mutabilityOfValue.isAssignableTo(mutability)) {
            return false
        }

        // What may be a token is no value of a type that cannot be one (see TokenRule), and whether an object may be
        // a token is up to its type arguments, too: a `Box<SystemClock>` is no `NonToken`. The base type says it all
        // where this type has no objection, where the value is known to be no token, and where the object has no
        // type arguments: it is of this very class then, and that has none.
        val objectsHaveNoTypeArguments = !baseType.kind.allowsSubtypes && baseType.typeParameters.isNullOrEmpty()
        return mayBeToken || typeOfValue?.mayBeToken == false || objectsHaveNoTypeArguments
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return when (other) {
            is RootResolvedTypeReference -> this.baseType == other.baseType
            is NullableTypeReference -> hasSameBaseTypeAs(other.nested)
            is BoundTypeArgument -> hasSameBaseTypeAs(other.type)
            else -> false
        }
    }

    /**
     * For example, given:
     *
     *     class Box<X> {
     *         nested: X = init
     *     }
     *
     *     interface A<T> {
     *     }
     *     interface B<U> : A<U> {
     *     }
     *     interface C<W> : B<Box<W>> {
     *     }
     *
     * then these are the return values of [getInstantiatedSupertype]:
     *
     * |`this`|`superBaseType`|return value|
     * |------|---------------|------------|
     * | `B<S32>` | `A`       | `A<S32>`   |
     * | `C<S32>` | `B`       | `B<Box<S32>>`   |
     * | `C<S32>` | `A`       | `A<Box<S32>>`   |
     * | `C<Box<E>>`   | `A`  | `A<Box<Box<E>>>` |
     *
     * @param superBaseType **must** be a supertype of [baseType] according to [BoundBaseType.isSubtypeOf]
     * @return a parameterized reference to that [superBaseType] where the arguments are in the namespace of [baseType].
     */
    fun getInstantiatedSupertype(superBaseType: BoundBaseType): RootResolvedTypeReference {
        return when (this.baseType) {
            superBaseType -> this
            context.swCtx.nothing -> superBaseType.getBoundReferenceAssertNoTypeParameters()
            // not inherentTypeBindings: checking the arguments against their bounds, as that does, is up to validate(),
            // and fails where the arguments contain TypeVariables of an ongoing inference
            else -> baseType.superTypes.getParameterizedSupertype(superBaseType).instantiateAllParameters(
                TypeUnification.forSubstitution(baseType.typeParameters ?: emptyList(), arguments ?: emptyList())
            )
        }
    }

    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return when (other) {
            is NullableTypeReference -> NullableTypeReference(closestCommonSupertypeWith(other.nested))
            is RootResolvedTypeReference -> {
                if (this.baseType == this.baseType.context.swCtx.nothing) {
                    return other.withMutability(this.assignmentMutability.union(other.mutability))
                }
                if (other.baseType == other.baseType.context.swCtx.nothing) {
                    return this.withMutability(this.mutability.union(other.assignmentMutability))
                }
                if (this == other) {
                    return this
                }
                if (this.equalsExceptMutability(other)) {
                    return withMutability(this.mutability.union(other.mutability))
                }
                var commonSuperBaseTypes = this.baseType.minimalCommonSupertypesWith(other.baseType)
                if (commonSuperBaseTypes.singleOrNull() === context.swCtx.any && this.baseType.isNonToken && other.baseType.isNonToken && !this.mayBeToken && !other.mayBeToken) {
                    // two values that are no tokens have that in common
                    commonSuperBaseTypes = listOf(context.swCtx.nonToken)
                }
                /*
                the common supertype can be defined in terms of itself: for `A : Equatable<A>` and `B : Equatable<B>`, it
                is `Equatable<out _the common supertype of A and B_>`, and so on. There is no finite notation for
                that, so nothing more specific than the top type is known about the inner one.
                 */
                val pair = setOf(this, other)
                val inProgress = commonSupertypesInProgress.get()
                if (!inProgress.add(pair)) {
                    return context.swCtx.getTopType(span ?: Span.UNKNOWN)
                }
                try {
                    // several base types if the two have more than one supertype in common, e.g. two classes that both
                    // implement the unrelated interfaces I and J have I & J in common
                    BoundIntersectionTypeReference.ofComponents(
                        context,
                        null,
                        commonSuperBaseTypes.map { commonSupertypeWithBase(other, it) },
                    )
                } finally {
                    inProgress.remove(pair)
                }
            }
            is GenericTypeReference,
            is ErroneousType,
            is BoundIntersectionTypeReference,
            is BoundUnionTypeReference,
            is BoundTypeArgument -> other.closestCommonSupertypeWith(this)
            is TypeVariable -> throw InternalCompilerError("not implemented as it was assumed that this can never happen")
        }
    }

    /**
     * @param commonSuperBaseType a supertype of both the base type of `this` and that of [other]
     * @return the type with the base type [commonSuperBaseType] that both `this` and [other] are subtypes of
     */
    private fun commonSupertypeWithBase(other: RootResolvedTypeReference, commonSuperBaseType: BoundBaseType): RootResolvedTypeReference {
        val transformedArguments = if (commonSuperBaseType.typeParameters.isNullOrEmpty()) null else {
            val commonSupertypeFromThis = this.getInstantiatedSupertype(commonSuperBaseType)
            val commonSupertypeFromOther = other.getInstantiatedSupertype(commonSuperBaseType)
            commonSupertypeFromThis.arguments?.zip(commonSupertypeFromOther.arguments ?: emptyList(), BoundTypeArgument::intersect)
        }
        return RootResolvedTypeReference(
            context,
            this.mutability.union(other.mutability),
            commonSuperBaseType,
            transformedArguments,
        )
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> = setOfNotNull(baseType.resolveMemberVariable(name))

    val memberFunctions: Collection<BoundOverloadSet<BoundMemberFunction>> get() = baseType.memberFunctions

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        return baseType.resolveMemberFunction(name)
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): RootResolvedTypeReference {
        return RootResolvedTypeReference(
            context,
            original,
            true,
            explicitMutability,
            baseType,
            arguments?.map { it.withTypeVariables(variables) },
            mutabilityParameter?.withTypeVariables(variables),
        )
    }

    /** unifies the [arguments] with those that [assigneeType] has for [baseType]; it must be a subtype of [baseType] */
    private fun unifyArguments(assigneeType: RootResolvedTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification {
        val selfArgs = this.arguments ?: emptyList()
        val assigneeArgs = assigneeType.getInstantiatedSupertype(this.baseType).arguments ?: emptyList()
        return selfArgs
            .zip(assigneeArgs)
            .fold(carry) { innerCarry, (targetArg, sourceArg) ->
                targetArg.unify(sourceArg, assignmentLocation, innerCarry)
            }
    }

    /**
     * For diagnostics about [assigneeType] not being assignable because of its mutability: the type variables in the
     * [arguments] are not bound yet at that point, and mean nothing to the user.
     * @return `this`, with the type variables replaced by what they are in [assigneeType]; `this` if that isn't possible.
     */
    private fun instantiateVariablesFrom(assigneeType: RootResolvedTypeReference, assignmentLocation: Span, carry: TypeUnification): BoundTypeReference {
        if (!mentionsTypeVariables || assigneeType.isNonNullableNothing) {
            return this
        }

        val goal = Triple(this, assigneeType, carry.stateOfVariables)
        val inProgress = goalsInProgress.get()
        if (!inProgress.add(goal)) {
            return this
        }
        try {
            val afterArguments = unifyArguments(assigneeType, assignmentLocation, carry)
            return if (afterArguments.getErrorsNotIn(carry).any()) this else instantiateFreeVariables(afterArguments)
        } finally {
            inProgress.remove(goal)
        }
    }

    override fun unify(assigneeType: BoundTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification {
        when (assigneeType) {
            is RootResolvedTypeReference -> {
                // this must be a subtype of other
                if (!(assigneeType.baseType isSubtypeOf this.baseType)) {
                    return carry.plusDiagnostic(
                        ValueNotAssignableDiagnostic(this, assigneeType, "${assigneeType.baseType.simpleName} is not a subtype of ${this.baseType.simpleName}", assignmentLocation)
                    )
                }

                // the modifiers must be compatible
                val mutabilityParameter = this.mutabilityParameter
                val assigneeMutabilityParameter = assigneeType.mutabilityParameter
                var carry = carry
                if (mutabilityParameter is TypeVariable) {
                    // being inferred: it takes the mutability of the value
                    carry = mutabilityParameter.unify(BoundTypeReference.mutabilityCarrier(context, assigneeType), assignmentLocation, carry)
                } else if (assigneeMutabilityParameter is TypeVariable && !baseType.isConst) {
                    // being inferred, too: it must fit this one; e.g. the other direction of an exact type argument
                    carry = assigneeMutabilityParameter.flippedUnify(BoundTypeReference.mutabilityCarrier(context, this), assignmentLocation, carry)
                } else if (mutabilityParameter != null && !baseType.isConst) {
                    // `^m X` takes a value only if it fits whatever `^m` is
                    val assigneeParameter = assigneeType.mutabilityParameter
                    val fits = assigneeType.assignmentMutability == TypeMutability.OWN
                        || assigneeType.baseType == context.swCtx.nothing
                        || (assigneeParameter != null && assigneeParameter.mutabilityDenoted == mutabilityParameter.mutabilityDenoted)
                    if (!fits) {
                        return carry.plusDiagnostic(
                            ValueNotAssignableDiagnostic(this, assigneeType, "cannot assign a ${assigneeType.mutability} value to a reference whose mutability is the parameter ^${(mutabilityParameter as? GenericTypeReference)?.parameter?.name}: it might be any of read, mut and const", assignmentLocation)
                        )
                    }
                } else if (!(assigneeType.assignmentMutability isAssignableTo this.assignmentMutability)) {
                    return carry.plusDiagnostic(
                        ValueNotAssignableDiagnostic(instantiateVariablesFrom(assigneeType, assignmentLocation, carry), assigneeType, "cannot assign a ${assigneeType.mutability} value to a ${this.mutability} reference", assignmentLocation)
                    )
                }

                /*
                this special case is necessary. Nothing is a subtype of every other possible type,
                which is something that cannot actually be denoted in source code (class Foo : Other<*> is not legal)
                 */
                if (assigneeType.baseType == assigneeType.baseType.context.swCtx.nothing) {
                    return carry
                }

                /*
                deciding this can come back to deciding it again, through supertypes with `in` type arguments
                (`class K : Cn<Cn<in K>>`, K to `Cn<in K>`), and would never finish. As Kennedy and Pierce do, the
                goal fails then: what holds only by assuming it doesn't hold.
                 */
                val goal = Triple(this, assigneeType, carry.stateOfVariables)
                val inProgress = goalsInProgress.get()
                if (!inProgress.add(goal)) {
                    return carry.plusDiagnostic(CyclicSubtypeCheckDiagnostic(this, assigneeType, assignmentLocation))
                }
                try {
                    val afterArguments = unifyArguments(assigneeType, assignmentLocation, carry)
                    if (afterArguments.getErrorsNotIn(carry).any()) {
                        return afterArguments
                    }

                    // it is a subtype. Still, a token is never frozen, and stays visible in the type of every reference to it
                    return TokenRule.check(this, assigneeType, assignmentLocation)?.let(afterArguments::plusDiagnostic) ?: afterArguments
                } finally {
                    inProgress.remove(goal)
                }
            }
            is ErroneousType -> return unify(assigneeType.asNothing, assignmentLocation, carry)
            is GenericTypeReference -> return unify(assigneeType.effectiveBound, assignmentLocation, carry)
            is BoundTypeArgument -> return when (assigneeType.variance) {
                TypeVariance.IN -> unify(context.swCtx.getTopType(assignmentLocation), assignmentLocation, carry)
                TypeVariance.OUT,
                TypeVariance.UNSPECIFIED -> unify(assigneeType.type, assignmentLocation, carry)
            }
            is TypeVariable -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
            is NullableTypeReference -> return carry.plusDiagnostic(
                ValueNotAssignableDiagnostic(this, assigneeType, "cannot assign a possibly null value to a non-null reference", assignmentLocation)
            )
            is BoundIntersectionTypeReference -> {
                return assigneeType.flippedUnify(
                    this,
                    assignmentLocation,
                    carry,
                    reason = { "no component of ($assigneeType) is a subtype of $this" },
                )
            }
            is BoundUnionTypeReference -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
        }
    }

    override fun instantiateFreeVariables(context: TypeUnification): RootResolvedTypeReference {
        return withInstantiatedMutabilityParameter(
            mutabilityParameter?.instantiateFreeVariables(context),
            arguments?.map { it.instantiateFreeVariables(context) },
        )
    }

    override fun instantiateAllParameters(context: TypeUnification): RootResolvedTypeReference {
        return withInstantiatedMutabilityParameter(
            mutabilityParameter?.instantiateAllParameters(context),
            arguments?.map { it.instantiateAllParameters(context) },
        )
    }

    /**
     * @param instantiatedParameter what the [mutabilityParameter] is instantiated with: a type parameter still, or a
     * carrier of a mutability (see [BoundTypeReference.mutabilityCarrier])
     */
    private fun withInstantiatedMutabilityParameter(instantiatedParameter: BoundTypeReference?, instantiatedArguments: List<BoundTypeArgument>?): RootResolvedTypeReference {
        if (instantiatedParameter == null) {
            return RootResolvedTypeReference(this.context, original, true, explicitMutability, baseType, instantiatedArguments)
        }
        val stillAParameter = instantiatedParameter.mutabilityParameter
            ?: instantiatedParameter.takeIf { it is GenericTypeReference || it is TypeVariable }
        if (stillAParameter != null) {
            return RootResolvedTypeReference(this.context, original, true, null, baseType, instantiatedArguments, stillAParameter)
        }
        val mutability = instantiatedParameter.mutability.let { if (it == TypeMutability.OWN) TypeMutability.MUTABLE else it }
        return RootResolvedTypeReference(this.context, original, true, mutability, baseType, instantiatedArguments)
    }

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        into.add(baseType)
        arguments?.forEach { it.collectBaseTypes(into) }
    }

    override fun asAstReference(): AstSimpleTypeReference {
        val mutabilityParameterName = (mutabilityParameter as? GenericTypeReference)?.parameter?.astNode?.name
        return original.takeUnless { modifiedSinceOriginal } ?: NamedTypeReference(
            simpleName,
            TypeReference.Nullability.of(this),
            if (mutabilityParameterName != null) null else mutability,
            null,
            arguments?.map { it.astNode },
            span,
            mutabilityParameterName,
        )
    }

    private val _string: String by lazy {
        var str = (mutabilityParameter as? GenericTypeReference)?.let { "^${it.parameter.name}" } ?: mutability.toString()
        str += " "

        str += when {
            baseType.canonicalName.packageName == EmergeConstants.CoreModule.NAME ||
            baseType.canonicalName.packageName == EmergeConstants.StdModule.NAME -> baseType.simpleName
            else -> baseType.canonicalName.toString()
        }

        if (arguments != null) {
            str += arguments.joinToString(
                prefix = "<",
                separator = ", ",
                postfix = ">",
            )
        }

        str
    }
    override fun toString(): String = _string

    override fun toBackendIr(): IrType {
        val raw = IrSimpleTypeImpl(baseType.toBackendIr(), this.mutability.toBackendIr(), false)
        if (arguments.isNullOrEmpty() || baseType.typeParameters.isNullOrEmpty()) {
            return raw
        }

        return IrParameterizedTypeImpl(
            raw,
            baseType.typeParameters.zip(arguments).associate { (param, arg) ->
                param.name to arg.toBackendIrAsTypeArgument()
            }
        )
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (javaClass != other?.javaClass) return false

        other as RootResolvedTypeReference

        if (mutability != other.mutability) return false
        if (mutabilityParameter?.mutabilityDenoted != other.mutabilityParameter?.mutabilityDenoted) return false
        return equalsExceptMutability(other)
    }

    private fun equalsExceptMutability(other: RootResolvedTypeReference): Boolean {
        if (baseType != other.baseType) return false
        if (arguments != other.arguments) return false

        return true
    }

    override fun hashCode(): Int {
        var result = baseType.hashCode()
        result = 31 * result + arguments.hashCode()
        result = 31 * result + mutability.hashCode()
        result = 31 * result + (mutabilityParameter?.mutabilityDenoted?.hashCode() ?: 0)
        return result
    }

    private companion object {
        val goalsInProgress: ThreadLocal<MutableSet<Triple<RootResolvedTypeReference, RootResolvedTypeReference, Any>>> = ThreadLocal.withInitial { HashSet() }
        val commonSupertypesInProgress: ThreadLocal<MutableSet<Set<RootResolvedTypeReference>>> = ThreadLocal.withInitial { HashSet() }
    }
}

internal class IrSimpleTypeImpl(
    override val baseType: IrBaseType,
    override val mutability: IrTypeMutability,
    override val isNullable: Boolean,
) : IrSimpleType {
    override fun toString() = independentToString()
    override fun asNullable(): IrSimpleType = IrSimpleTypeImpl(baseType, mutability, true)
}

internal class IrParameterizedTypeImpl(
    override val simpleType: IrSimpleType,
    override val arguments: Map<String, IrParameterizedType.Argument>,
) : IrParameterizedType {
    override fun toString() = independentToString()

    override fun asNullable(): IrParameterizedType = IrParameterizedTypeImpl(simpleType.asNullable(), arguments)

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is IrParameterizedTypeImpl) return false

        if (simpleType != other.simpleType) return false
        if (arguments != other.arguments) return false

        return true
    }

    override fun hashCode(): Int {
        var result = simpleType.hashCode()
        result = 31 * result + arguments.hashCode()
        return result
    }
}