package compiler.binding.type

import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.diagnostic.Diagnosis
import compiler.lexer.Span

class NullableTypeReference private constructor(
    internal val nested: BoundTypeReference
): BoundTypeReference {
    override val context = nested.context
    override val simpleName get() = nested.simpleName
    override val mutability get() = nested.mutability
    override val assignmentMutability get() = nested.assignmentMutability
    override val baseTypeOfLowerBound get() = nested.baseTypeOfLowerBound
    override val span get() = nested.span
    override val isNullable = true
    override val isReferredInSlot get() = nested.isReferredInSlot
    override val isNonNullableNothing = false
    override val isPartiallyUnresolved get()= nested.isPartiallyUnresolved
    override val isErroneous get()= nested.isErroneous

    override val mentionsTypeVariables: Boolean get() = nested.mentionsTypeVariables
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = nested.mentionsTypeVariable(parameter)
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = nested.mentionsTypeParameter(parameter)
    override val mentionsTypeParameters: Boolean get() = nested.mentionsTypeParameters
    override val isReadInAllInstantiations: Boolean get() = nested.isReadInAllInstantiations
    override val isOrIntersectsGenericTypeReference: Boolean get() = nested.isOrIntersectsGenericTypeReference
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>) = nested.mayBeTokenUnless(nonTokenParameters)

    override fun defaultMutabilityTo(mutability: TypeMutability?): BoundTypeReference {
        return rewrap(nested.defaultMutabilityTo(mutability))
    }

    override fun withMutability(mutability: TypeMutability?): BoundTypeReference {
        return rewrap(nested.withMutability(mutability))
    }

    override fun withMutabilityUnionedWith(mutability: TypeMutability?): BoundTypeReference {
        return rewrap(nested.withMutabilityUnionedWith(mutability))
    }

    override fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference {
        return rewrap(nested.withMutabilityLimitedTo(limitToMutability))
    }

    override val mutabilityParameter get() = nested.mutabilityParameter
    override fun withMutabilityParameter(parameter: BoundTypeReference) = rewrap(nested.withMutabilityParameter(parameter))

    override fun withTypeArgumentsLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference {
        val limited = nested.withTypeArgumentsLimitedTo(limitToMutability)
        return if (limited === nested) this else rewrap(limited)
    }

    override fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference {
        val limited = nested.limitedThrough(carrier)
        return if (limited === nested) this else rewrap(limited)
    }

    override fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference {
        val mapped = nested.withParametersLimitedThrough(parameters, carrier)
        return if (mapped === nested) this else rewrap(mapped)
    }

    override fun limitedAsTypeArgument(limitToMutability: TypeMutability?): BoundTypeReference {
        val limited = nested.limitedAsTypeArgument(limitToMutability)
        return if (limited === nested) this else rewrap(limited)
    }

    override fun isDeeplyConst(mayBeRead: Boolean, typeArgumentsMayBeRead: Boolean) = nested.isDeeplyConst(mayBeRead, typeArgumentsMayBeRead)
    override fun holdsOnlyConst() = nested.holdsOnlyConst()
    override fun isTokenByBaseType() = nested.isTokenByBaseType()
    override val cannotChangeThrough get() = nested.cannotChangeThrough
    override fun firstTypeArgumentNotCheckableAtRuntime() = nested.firstTypeArgumentNotCheckableAtRuntime()

    override fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference {
        return when (nullability) {
            TypeReference.Nullability.NULLABLE -> this
            TypeReference.Nullability.UNSPECIFIED -> this
            TypeReference.Nullability.NOT_NULLABLE -> nested.withCombinedNullability(nullability)
        }
    }

    override fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        nested.validate(forUsage, diagnosis)
    }

    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return rewrap(nested.closestCommonSupertypeWith(if (other is NullableTypeReference) other.nested else other))
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> {
        return nested.findMemberVariable(name)
    }

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        return nested.findMemberFunction(name)
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeReference {
        return rewrap(nested.withTypeVariables(variables))
    }

    override fun unify(
        assigneeType: BoundTypeReference,
        assignmentLocation: Span,
        carry: TypeUnification,
    ): TypeUnification {
        return when(assigneeType) {
            is NullableTypeReference -> nested.unify(assigneeType.nested, assignmentLocation, carry)
            is BoundTypeArgument -> when (assigneeType.variance) {
                TypeVariance.IN -> unify(context.swCtx.getTopType(assignmentLocation), assignmentLocation, carry)
                TypeVariance.OUT,
                TypeVariance.UNSPECIFIED -> unify(assigneeType.type, assignmentLocation, carry)
            }
            // null is taken care of by this; what's left is whether the type parameter or intersection, made non-null, fits the nested type
            is GenericTypeReference,
            is BoundIntersectionTypeReference -> nested.unify(assigneeType.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE), assignmentLocation, carry)
            is TypeVariable -> assigneeType.flippedUnify(this, assignmentLocation, carry)
            // each component, nullable or not, has to be assignable to this
            is BoundUnionTypeReference -> assigneeType.flippedUnify(this, assignmentLocation, carry)
            else -> nested.unify(assigneeType, assignmentLocation, carry)
        }
    }

    override fun instantiateFreeVariables(context: TypeUnification): BoundTypeReference {
        return rewrap(nested.instantiateFreeVariables(context))
    }

    override fun instantiateAllParameters(context: TypeUnification): BoundTypeReference {
        return rewrap(nested.instantiateAllParameters(context))
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return nested.hasSameBaseTypeAs(other)
    }

    override fun possibleRuntimeTypes(): PossibleRuntimeTypes = when (val ofNested = nested.possibleRuntimeTypes()) {
        is PossibleRuntimeTypes.Closed -> ofNested.copy(includesNull = true)
        is PossibleRuntimeTypes.Open -> ofNested
    }

    override fun isDisjointWith(other: BoundTypeReference): Boolean {
        return nested.isDisjointWith(other)
    }

    override val inherentTypeBindings get() = nested.inherentTypeBindings

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        nested.collectBaseTypes(into)
    }

    override fun asAstReference(): TypeReference {
        return nested.asAstReference().withNullability(TypeReference.Nullability.NULLABLE)
    }

    override fun toBackendIr() = nested.toBackendIr().asNullable()

    override fun toString(): String = when (nested) {
        is BoundIntersectionTypeReference -> nested.toString(nullableComponents = true)
        is BoundUnionTypeReference -> "($nested)?"
        else -> "$nested?"
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is NullableTypeReference) return false

        return this.nested == other.nested
    }

    override fun hashCode(): Int {
        var hashCode = javaClass.hashCode()
        hashCode = hashCode * 31 + nested.hashCode()
        return hashCode
    }

    private fun rewrap(newNested: BoundTypeReference): BoundTypeReference {
        if (newNested === nested) {
            return this
        }

        if (newNested is NullableTypeReference) {
            return newNested
        }

        return NullableTypeReference(newNested.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE))
    }

    companion object {
        operator fun invoke(nested: BoundTypeReference): BoundTypeReference {
            return when (nested) {
                is NullableTypeReference -> nested
                else -> NullableTypeReference(nested.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE))
            }
        }
    }
}