package compiler.binding.type

import compiler.lexer.IdentifierToken
import compiler.ast.type.SlotOwnership
import compiler.InternalCompilerError
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.type.BoundUnionTypeReference.Companion.unionedComponents
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.MutabilityParameterMisuseDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.handleCyclicInvocation
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrGenericTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.api.ir.independentToString

class GenericTypeReference private constructor(
    val parameter: BoundTypeParameter,
    override val span: Span?,
    /**
     * The mutability written (`mut T`) or applied to this reference: a value of it is a [parameter] of a mutability
     * that fits this one.
     */
    val givenMutability: TypeMutability?,
    /**
     * Whether a `!` made the [effectiveBound] non-nullable, where the bound of [parameter] is nullable.
     */
    val isNarrowed: Boolean,
    private val typeVariables: Set<BoundTypeParameter>,
    /**
     * `^m T`: a value of [parameter], limited to whatever mutability `^m` stands for; see
     * [BoundTypeReference.mutabilityParameter]
     */
    override val mutabilityParameter: BoundTypeReference? = null,
    /** a `^q` written on this reference that doesn't resolve to a mutability parameter; reported by [validate] */
    private val unresolvedMutabilityParameter: IdentifierToken? = null,
) : BoundTypeReference {
    override val context = parameter.context

    val effectiveBound: BoundTypeReference by lazy {
        var bound = parameter.bound
        if (givenMutability != null) {
            bound = bound.withMutability(givenMutability)
        }
        if (mutabilityParameter != null) {
            bound = bound.withMutabilityParameter(mutabilityParameter)
        }
        if (isNarrowed) {
            bound = bound.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
        }
        if (typeVariables.isNotEmpty()) {
            bound = bound.withTypeVariables(typeVariables)
        }
        bound
    }

    internal val hasTypeVariables: Boolean get() = typeVariables.isNotEmpty()

    override val simpleName get() = parameter.name
    override val isNullable get() = effectiveBound.isNullable
    override val mutability: TypeMutability get() = effectiveBound.mutability
    override val assignmentMutability: TypeMutability get() = effectiveBound.assignmentMutability
    override val baseTypeOfLowerBound get()= effectiveBound.baseTypeOfLowerBound
    // the members of a T are those of its bound, of the type arguments there: `t.value` with `T : mut Box<A>` is an A
    override val inherentTypeBindings get() = throughBound(TypeUnification.EMPTY) { effectiveBound.inherentTypeBindings }
    override val isNonNullableNothing get() = effectiveBound.isNonNullableNothing
    override val isPartiallyUnresolved get() = throughBound(false) { effectiveBound.isPartiallyUnresolved }

    override val mentionsTypeVariables: Boolean get() = hasTypeVariables
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = false
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = this.parameter == parameter
    override val mentionsTypeParameters: Boolean get() = true
    override val isReadInAllInstantiations: Boolean get() = false
    override val isOrIntersectsGenericTypeReference: Boolean get() = true
    override val isErroneous = false
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>): Boolean {
        if (parameter in nonTokenParameters) {
            return false
        }
        return throughBound(false) { effectiveBound.mayBeTokenUnless(nonTokenParameters) }
    }

    /**
     * In its own bound (`T : const Comparable<T>`), the parameter is const unless something else in the bound isn't,
     * or this reference to it says otherwise (`T : const Comparable<mut T>`).
     * @see isDeeplyConst
     */
    internal val boundIsDeeplyConst: Boolean get() = throughBound(onCycle = isAtMostLimitedToConst) { effectiveBound.isDeeplyConst() }

    private val isAtMostLimitedToConst: Boolean get() = (givenMutability == null || givenMutability == TypeMutability.IMMUTABLE)
        && (mutabilityParameter == null || mutabilityParameter.carriedMutability == TypeMutability.IMMUTABLE)

    override fun withMutability(mutability: TypeMutability?): GenericTypeReference {
        if (mutability == givenMutability && mutabilityParameter == null) {
            return this
        }
        return copy(givenMutability = mutability, mutabilityParameter = null)
    }

    override fun withMutabilityUnionedWith(mutability: TypeMutability?): GenericTypeReference {
        val combinedMutability = mutability?.let { this.mutability.union(it) } ?: return this
        if (combinedMutability == this.mutability) {
            return this
        }
        return copy(givenMutability = combinedMutability)
    }

    override fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): GenericTypeReference = limitedAsTypeArgument(limitToMutability)

    /**
     * A value of this type parameter as read through a reference of [limitToMutability]: whatever the parameter is
     * instantiated with, limited to that, unless it is a ref one (see [withMutabilityOfParameter]). That is a value of
     * the parameter with a carrier of the mutability as its [mutabilityParameter]; not a value of the parameter.
     */
    override fun limitedAsTypeArgument(limitToMutability: TypeMutability?): GenericTypeReference {
        if (limitToMutability != TypeMutability.READONLY && limitToMutability != TypeMutability.IMMUTABLE) {
            return this
        }
        if (boundIsDeeplyConst || mutabilityParameter?.carriedMutability?.isAssignableTo(limitToMutability) == true) {
            return this
        }
        return withMutabilityParameter(BoundTypeReference.mutabilityCarrier(context, limitToMutability))
    }

    override fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference {
        val parameter = carrier.mutabilityParameter ?: return limitedAsTypeArgument(carrier.mutability)
        if (boundIsDeeplyConst || mutabilityParameter != null) {
            return this
        }
        return withMutabilityParameter(parameter)
    }

    override fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference {
        return if (parameter in parameters) limitedThrough(carrier) else this
    }

    override fun isDeeplyConst(mayBeRead: Boolean, typeArgumentsMayBeRead: Boolean) = !hasTypeVariables && boundIsDeeplyConst
    override val canChangeThrough get() = hasTypeVariables || !boundIsDeeplyConst

    override fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference {
        return when(nullability) {
            TypeReference.Nullability.UNSPECIFIED -> this
            TypeReference.Nullability.NULLABLE -> NullableTypeReference(this)
            // narrowing a parameter of a non-nullable bound changes nothing, so in its own bound it is narrowed regardless
            TypeReference.Nullability.NOT_NULLABLE -> if (parameter.isResolvingBound || isNullable) copy(isNarrowed = true) else this
        }
    }

    override fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        if (parameter.isMutabilityParameter) {
            diagnosis.add(MutabilityParameterMisuseDiagnostic(
                "^${parameter.name} is a mutability parameter, not a type; write it in the place of a mutability: ^${parameter.name} Foo",
                span ?: forUsage.usageLocation,
            ))
            return
        }
        unresolvedMutabilityParameter?.let {
            diagnosis.add(MutabilityParameterMisuseDiagnostic("There is no mutability parameter ^${it.value} here", it.span))
        }
        throughBound(Unit) { effectiveBound.validate(forUsage, diagnosis) }
    }

    override fun withMutabilityParameter(parameter: BoundTypeReference): GenericTypeReference {
        return copy(givenMutability = null, mutabilityParameter = parameter)
    }

    /**
     * Runs [action] on the [effectiveBound], unless that of [parameter] is being walked already, as for the parameter
     * itself in its own bound (`T : Comparable<T>`).
     */
    private inline fun <R> throughBound(onCycle: R, action: () -> R): R {
        val inProgress = parametersWithBoundInProgress.get()
        if (!inProgress.add(parameter)) {
            return onCycle
        }
        try {
            return action()
        } finally {
            inProgress.remove(parameter)
        }
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return when (other) {
            is GenericTypeReference -> this.parameter === other.parameter
            is NullableTypeReference -> hasSameBaseTypeAs(other.nested)
            else -> false
        }
    }

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        return effectiveBound.findMemberFunction(name)
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> {
        return effectiveBound.findMemberVariable(name)
    }

    override fun unify(assigneeType: BoundTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification {
        return when (assigneeType) {
            is NullableTypeReference -> {
                // TODO: try the assignment ignoring the nullability problem. If it works, report the nullability problem
                // otherwise, report the bigger/harder to fix problem first. This requires code in TypeUnification
                // that can determine success/failure of a sub-unification
                carry.plusDiagnostic(ValueNotAssignableDiagnostic(this, assigneeType, "Cannot assign a possibly null value to a non-nullable reference", assignmentLocation))
            }
            is ErroneousType -> unify(assigneeType.asNothing, assignmentLocation, carry)
            is RootResolvedTypeReference -> {
                if (assigneeType.isNonNullableNothing && assigneeType.assignmentMutability.isAssignableTo(this.assignmentMutability)) carry else carry.plusDiagnostic(ValueNotAssignableDiagnostic(
                    this,
                    assigneeType,
                    "$assigneeType cannot be proven to be a subtype of $this",
                    assignmentLocation,
                ))
            }
            is TypeVariable -> assigneeType.flippedUnify(this, assignmentLocation, carry)
            is BoundTypeArgument -> when (assigneeType.variance) {
                TypeVariance.OUT,
                TypeVariance.UNSPECIFIED -> unify(assigneeType.type, assignmentLocation, carry)
                TypeVariance.IN -> unify(context.swCtx.getTopType(span ?: Span.UNKNOWN), assignmentLocation, carry)
            }
            is GenericTypeReference -> {
                // current assumption: confusing two distinct generics with the same name is not possible, given
                // that it is forbidden to shadow type variables (e.g. class A<T> { fun foo<T>() {} })
                if (assigneeType.parameter != this.parameter) {
                    // another type parameter is a subtype of this one where its bound is
                    val viaBound = unify(assigneeType.effectiveBound, assignmentLocation, carry)
                    if (viaBound.getErrorsNotIn(carry).none()) {
                        return viaBound
                    }
                } else if (this.mutabilityParameter is TypeVariable) {
                    // `^m T` with `^m` being inferred takes a `T` of any mutability, `^m` is that of the value
                    return this.mutabilityParameter.unify(BoundTypeReference.mutabilityCarrier(context, assigneeType.effectiveBound), assignmentLocation, carry)
                } else if (
                    // a `T` limited to a mutability parameter is no `T`, and vice versa
                    acceptsViewOf(assigneeType)
                    && assigneeType.assignmentMutability.isAssignableTo(this.assignmentMutability)
                    && (!assigneeType.isNullable || this.isNullable)
                ) {
                    // the same type parameter; an own value of it must not freeze where it may be a token
                    return TokenRule.check(this, assigneeType, assignmentLocation)?.let(carry::plusDiagnostic) ?: carry
                }
                return carry.plusDiagnostic(ValueNotAssignableDiagnostic(
                    this,
                    assigneeType,
                    "$assigneeType cannot be proven to be a subtype of $this",
                    assignmentLocation,
                ))
            }
            is BoundIntersectionTypeReference -> {
                return assigneeType.flippedUnify(
                    this,
                    assignmentLocation,
                    carry,
                    reason = { "$assigneeType cannot be proven to be a subtype of $this" },
                )
            }
            is BoundUnionTypeReference -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
        }
    }

    /**
     * Whether a value of [other] - a reference to the same type parameter - is one of this view of it (see
     * [limitedAsTypeArgument]): any value of the parameter is one of it, read; a view of a mutability is one of the
     * views of the mutabilities it is assignable to; one of a mutability parameter only of that same parameter. A
     * view is a value of the parameter with the mutability it is limited to, so it is one of `read T`, too.
     */
    private fun acceptsViewOf(other: GenericTypeReference): Boolean {
        val own = mutabilityParameter
        val others = other.mutabilityParameter
        if (own?.mutabilityDenoted == others?.mutabilityDenoted) {
            return true
        }
        if (own == null && others != null) {
            val viewMutability = others.carriedMutability ?: TypeMutability.READONLY
            return givenMutability != null && viewMutability.isAssignableTo(givenMutability)
        }
        val ownMutability = own?.carriedMutability ?: return false
        if (others == null) {
            return ownMutability == TypeMutability.READONLY
        }
        return others.carriedMutability?.isAssignableTo(ownMutability) == true
    }

    override val mutabilityDenoted: MutabilityDenotation get() = mutabilityParameter?.mutabilityDenoted ?: MutabilityDenotation.Parameter(parameter)

    override fun defaultMutabilityTo(mutability: TypeMutability?): GenericTypeReference {
        /*
        the mutability of a parameter-type is never known exactly in the generic code,
        hence there is no point in defaulting the mutability. E.g. this code:

        class SomeBox<T> {
            var value: T = init
        }

        in this case, the `var` allows the `value` member var to be reassigned. But that doesn't mean
        that the type of the member variable should me `mut T`. For `SomeBox<const Any>` that would even be
        nonsensical. This method being a noop correctly implements this special case.

        */
        return this
    }

    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return when (other) {
            is GenericTypeReference -> {
                if (this.isSubtypeOf(other)) {
                    other
                } else if (other.isSubtypeOf(this)) {
                    this
                } else {
                    effectiveBound.closestCommonSupertypeWith(other.effectiveBound)
                }
            }
            is BoundTypeArgument,
            is BoundUnionTypeReference -> other.closestCommonSupertypeWith(this)
            is TypeVariable -> throw InternalCompilerError("not implemented as it was assumed that this can never happen")
            is RootResolvedTypeReference -> {
                if (other.baseType == context.swCtx.nothing && other.assignmentMutability.isAssignableTo(this.assignmentMutability)) {
                    return this
                }

                return effectiveBound.closestCommonSupertypeWith(other)
            }
            else -> effectiveBound.closestCommonSupertypeWith(other)
        }
    }

    override fun instantiateFreeVariables(context: TypeUnification): BoundTypeReference {
        return this
    }

    override fun instantiateAllParameters(context: TypeUnification): BoundTypeReference {
        var instantiated = context.getFinalTypeFor(this.parameter)
        if (mutabilityParameter != null) {
            instantiated = withMutabilityOfParameter(instantiated, mutabilityParameter.instantiateAllParameters(context))
        } else if (givenMutability != null) {
            instantiated = withGivenMutability(instantiated, givenMutability)
        }
        if (isNarrowed) {
            instantiated = instantiated.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
        }
        return instantiated
    }

    /**
     * @return the type of `^m T` when `T` is instantiated to [instantiated], and `^m` to [instantiatedMutabilityParameter]:
     * the instantiation of `T`, limited to that mutability; or with that mutability parameter, while it is one still
     */
    private fun withMutabilityOfParameter(instantiated: BoundTypeReference, instantiatedMutabilityParameter: BoundTypeReference): BoundTypeReference {
        return instantiated.limitedThrough(BoundTypeReference.asMutabilityCarrier(context, instantiatedMutabilityParameter))
    }

    /**
     * @return the type of `m T` when `T` is instantiated to [instantiated], with `m` being [givenMutability]. A value of
     * type `m T` is a `T` with a mutability that is assignable to `m`. Unions are handled by component: `const T` for
     * `A | mut B` is `const A | (own B & NonToken)`, the same as for `A` and `mut B` separately.
     */
    private fun withGivenMutability(instantiated: BoundTypeReference, givenMutability: TypeMutability): BoundTypeReference {
        if (instantiated is BoundTypeArgument) {
            // keep the type argument, apply the mutability to its type
            val inner = withGivenMutability(instantiated.type, givenMutability)
            if (inner == instantiated.type) {
                return instantiated
            }
            return BoundTypeArgument(context, AstSpecificTypeArgument(instantiated.variance, inner.asAstReference(), instantiated.ownership == SlotOwnership.REF), instantiated.variance, inner)
        }

        val components = instantiated.unionedComponents()
        if (components.size > 1) {
            return BoundUnionTypeReference.ofComponents(context, null, components.map { withGivenMutability(it, givenMutability) })
        }

        val isNoToken = givenMutability == TypeMutability.IMMUTABLE || !instantiated.let { (it as? BoundTypeArgument)?.type ?: it }.mayBeToken
        val withMutability = instantiated.withMutability(instantiated.mutability.intersect(givenMutability))
        if (isNoToken) {
            // const values are never tokens. `const T` for a `mut X` is an `own X`, as is `mut T` for a `const X`;
            // but `own X` alone doesn't say that it can't be a token anymore
            return with(BoundIntersectionTypeReference) { withMutability.asNoToken() }
        }
        return withMutability
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeReference {
        val withTypeVariableBound = copy(typeVariables = typeVariables + variables, mutabilityParameter = mutabilityParameter?.withTypeVariables(variables))

        if (this.parameter !in variables) {
            return withTypeVariableBound
        }

        return TypeVariable(withTypeVariableBound)
    }

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        handleCyclicInvocation(
            context = this,
            action = { parameter.bound.collectBaseTypes(into) },
            onCycle = {}
        )
    }

    override fun asAstReference(): NamedTypeReference = NamedTypeReference(
        parameter.name,
        if (isNarrowed) TypeReference.Nullability.NOT_NULLABLE else TypeReference.Nullability.UNSPECIFIED,
        givenMutability,
        span = span,
    )

    private fun isSubtypeOf(other: GenericTypeReference): Boolean {
        if (this.parameter == other.parameter) {
            return this.assignmentMutability.isAssignableTo(other.assignmentMutability) && (!this.isNullable || other.isNullable)
        }

        val bound = this.effectiveBound
        if (bound !is GenericTypeReference) {
            return false
        }

        return bound.isSubtypeOf(other)
    }

    private fun copy(
        givenMutability: TypeMutability? = this.givenMutability,
        isNarrowed: Boolean = this.isNarrowed,
        typeVariables: Set<BoundTypeParameter> = this.typeVariables,
        mutabilityParameter: BoundTypeReference? = this.mutabilityParameter,
        unresolvedMutabilityParameter: IdentifierToken? = this.unresolvedMutabilityParameter,
    ) = GenericTypeReference(parameter, span, givenMutability, isNarrowed, typeVariables, mutabilityParameter, unresolvedMutabilityParameter)

    fun withUnresolvedMutabilityParameter(name: IdentifierToken) = copy(unresolvedMutabilityParameter = name)

    override fun toBackendIr(): IrType = IrGenericTypeReferenceImpl(
        parameter.toBackendIr(),
        nullabilityOverride = if (isNarrowed) false else null,
        givenMutability = givenMutability?.toBackendIr(),
    ) { effectiveBound.toBackendIr() }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is GenericTypeReference) return false

        if (other.parameter != this.parameter) return false
        if (other.mutabilityParameter?.mutabilityDenoted != this.mutabilityParameter?.mutabilityDenoted) return false
        if (other.mutability != this.mutability) return false
        if (other.isNullable != this.isNullable) return false
        if (other.typeVariables != this.typeVariables) return false

        return true
    }

    override fun hashCode(): Int {
        var result = mutability.hashCode()
        result = 31 * result + parameter.hashCode()
        result = 31 * result + isNullable.hashCode()
        return result
    }

    override fun toString(): String {
        var str = ""

        when (val denotedMutability = mutabilityParameter?.mutabilityDenoted) {
            // `^m T`: the mutability of the value is that of the parameter
            is MutabilityDenotation.Parameter -> str += "^${denotedMutability.parameter.name} "
            // a view of the parameter, e.g. `read T`: the value is not one of the parameter itself
            is MutabilityDenotation.Concrete -> str += "${denotedMutability.mutability} "
            null -> if (givenMutability != null || mutability != parameter.bound.mutability) {
                str += "$mutability "
            }
        }

        str += simpleName
        return str
    }

    companion object {
        private val parametersWithBoundInProgress = ThreadLocal.withInitial { HashSet<BoundTypeParameter>() }

        operator fun invoke(original: NamedTypeReference, parameter: BoundTypeParameter): BoundTypeReference {
            return GenericTypeReference(parameter, original.span, original.mutability, false, emptySet())
                .withCombinedNullability(original.nullability)
        }
    }
}

internal class IrGenericTypeReferenceImpl(
    override val parameter: IrBaseType.Parameter,
    override val nullabilityOverride: Boolean? = null,
    override val givenMutability: IrTypeMutability? = null,
    computeEffectiveBound: () -> IrType,
) : IrGenericTypeReference {
    override val effectiveBound: IrType by lazy(computeEffectiveBound)
    override fun toString() = independentToString()
    override fun asNullable(): IrGenericTypeReference = IrGenericTypeReferenceImpl(parameter, nullabilityOverride = true, givenMutability = givenMutability) { effectiveBound.asNullable() }
}