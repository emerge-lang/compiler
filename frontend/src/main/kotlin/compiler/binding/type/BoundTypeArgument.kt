package compiler.binding.type

import compiler.ast.type.*
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import compiler.binding.type.BoundUnionTypeReference.Companion.unionedComponents
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.ownTypeArgument
import compiler.diagnostic.wildcardTypeArgumentWithVariance
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeVariance

class BoundTypeArgument(
    override val context: CTContext,
    val astNode: AstTypeArgument,
    val variance: TypeVariance,
    val type: BoundTypeReference,
) : BoundTypeReference {
    init {
        check(type !is BoundTypeArgument)
    }
    /** see [SlotOwnership] */
    val ownership: SlotOwnership get() = if ((astNode as? AstSpecificTypeArgument)?.isRef == true) SlotOwnership.REF else SlotOwnership.OWNED

    override val isReferredInSlot get() = ownership == SlotOwnership.REF
    override val isNullable get() = type.isNullable
    override val mutability get() = type.mutability
    override val assignmentMutability get() = type.assignmentMutability
    override val baseTypeOfLowerBound get()= type.baseTypeOfLowerBound
    override val simpleName get() = toString()
    override val span get() = astNode.span
    override val isNonNullableNothing get() = type.isNonNullableNothing
    override val isPartiallyUnresolved get()= type.isPartiallyUnresolved

    override val mentionsTypeVariables: Boolean get() = type.mentionsTypeVariables
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = type.mentionsTypeVariable(parameter)
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = type.mentionsTypeParameter(parameter)
    override val mentionsTypeParameters: Boolean get() = type.mentionsTypeParameters
    override val isReadInAllInstantiations: Boolean get() = type.isReadInAllInstantiations
    override val isOrIntersectsGenericTypeReference: Boolean get() = type.isOrIntersectsGenericTypeReference
    override val isErroneous get()= type.isErroneous
    // an `in` argument reads as Any?
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>) = variance == TypeVariance.IN || type.mayBeTokenUnless(nonTokenParameters)

    override val inherentTypeBindings: TypeUnification
        get() = TypeUnification.EMPTY

    override fun defaultMutabilityTo(mutability: TypeMutability?): BoundTypeArgument = BoundTypeArgument(
        context,
        astNode,
        variance,
        type.defaultMutabilityTo(when (mutability) {
            TypeMutability.OWN -> TypeMutability.READONLY
            else -> mutability
        }),
    )

    override fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        forUsage.validateForTypeVariance(variance, diagnosis)
        // Nothing has no values that could be referenced twice; `own Nothing` is how the bottom type is written
        fun isNothing(t: BoundTypeReference) = t.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE).isNonNullableNothing
        val declaredOwnWithValues = if (astNode is AstSpecificTypeArgument) {
            val declared = astNode.type
            val boundComponents = type.unionedComponents()
            // for a union, check each component: `A | own Nothing` is fine, `own A | B` is not
            if (declared is AstUnionType && declared.components.size == boundComponents.size) {
                declared.components.zip(boundComponents).any { (ast, bound) -> ast.isDeclaredOwn && !isNothing(bound) }
            } else {
                declared.isDeclaredOwn && !isNothing(type)
            }
        } else false
        if (declaredOwnWithValues) {
            diagnosis.ownTypeArgument(this)
        }
        type.validate(forUsage.deriveIrrelevant(), diagnosis)
        if (astNode is AstWildcardTypeArgument && astNode.variance != TypeVariance.UNSPECIFIED) {
            diagnosis.wildcardTypeArgumentWithVariance(this)
        }
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeArgument {
        return BoundTypeArgument(context, astNode, variance, type.withTypeVariables(variables))
    }

    override fun unify(assigneeType: BoundTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification {
        if (assigneeType !is BoundTypeArgument && this.variance == TypeVariance.OUT) {
            if (assigneeType.isNonNullableNothing) {
                return carry
            }

            return carry.plusDiagnostic(ValueNotAssignableDiagnostic(this, assigneeType, "Cannot assign to a reference of an out-variant type", assignmentLocation))
        }

        when (assigneeType) {
            is RootResolvedTypeReference,
            is NullableTypeReference -> {
                return type.unify(assigneeType, assignmentLocation, carry)
            }
            is BoundTypeArgument -> {
                // a bare type parameter takes the ownership along with the type
                if (this.type !is TypeVariable && !ownershipAccepts(assigneeType, exactly = this.variance == TypeVariance.UNSPECIFIED)) {
                    return carry.plusDiagnostic(ValueNotAssignableDiagnostic(this, assigneeType, "the elements are ${if (assigneeType.ownership == SlotOwnership.REF) "referred to" else "owned"} there, they would be ${if (ownership == SlotOwnership.REF) "referred to" else "owned"} here", assignmentLocation))
                }
                if (this.variance == TypeVariance.UNSPECIFIED) {
                    val type = this.type
                    if (type is TypeVariable) {
                        carry.plusCapture(type.parameter, assigneeType, assignmentLocation)?.let { return it }
                    }

                    if (assigneeType.variance != TypeVariance.UNSPECIFIED) {
                        return carry.plusDiagnostic(ValueNotAssignableDiagnostic(this, assigneeType, "cannot assign an ${assigneeType.variance}-variant value to an exact-variant reference", assignmentLocation))
                    }

                    // target needs to use the type in both IN and OUT fashion -> source must match exactly
                    val carry2 = type.unify(assigneeType.type, assignmentLocation, carry)
                    return assigneeType.type.unify(this.type, assignmentLocation, carry2)
                }

                if (this.variance == TypeVariance.OUT) {
                    if (assigneeType.variance == TypeVariance.OUT || assigneeType.variance == TypeVariance.UNSPECIFIED) {
                        // a variable takes the ownership along with the type, see instantiateWith
                        val referredAssignee = assigneeType.takeIf { this.type is TypeVariable && it.ownership == SlotOwnership.REF }
                        return this.type.unify(referredAssignee ?: assigneeType.type, assignmentLocation, carry)
                    }

                    check(assigneeType.variance == TypeVariance.IN)
                    return this.type.unify(context.swCtx.getTopType(assigneeType.span ?: Span.UNKNOWN), assignmentLocation, carry)
                }

                check(this.variance == TypeVariance.IN)
                if (assigneeType.variance == TypeVariance.IN || assigneeType.variance == TypeVariance.UNSPECIFIED) {
                    // IN variance reverses the hierarchy direction
                    return assigneeType.type.unify(this.type, assignmentLocation, carry)
                }

                return context.swCtx.getBottomType(assigneeType.span ?: Span.UNKNOWN).unify(this.type, assignmentLocation, carry)
            }
            is GenericTypeReference -> {
                return type.unify(assigneeType, assignmentLocation, carry)
            }
            is BoundIntersectionTypeReference -> return assigneeType.flippedUnify(this, assignmentLocation, carry) {
                "$assigneeType is not a subtype of $this"
            }
            is BoundUnionTypeReference -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
            is ErroneousType -> {
                return unify(assigneeType.asNothing, assignmentLocation, carry)
            }
            is TypeVariable -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
        }
    }

    /**
     * @see BoundTypeReference.instantiateFreeVariables
     */
    override fun instantiateFreeVariables(context: TypeUnification): BoundTypeArgument {
        return instantiateWith(context, type.instantiateFreeVariables(context), keepAstNode = true)
    }

    override fun instantiateAllParameters(context: TypeUnification): BoundTypeArgument {
        return instantiateWith(context, type.instantiateAllParameters(context), keepAstNode = false)
    }

    private fun instantiateWith(context: TypeUnification, typeInstantiated: BoundTypeReference, keepAstNode: Boolean): BoundTypeArgument {
        var nestedInstantiated = typeInstantiated
        var isNullable: Boolean
        if (nestedInstantiated is NullableTypeReference) {
            isNullable = true
            nestedInstantiated = nestedInstantiated.nested
        } else {
            isNullable = false
        }
        val resultVariance: TypeVariance
        // a bare type parameter as the type argument (`Array<T>`) has the ownership of what it is bound to
        var isRef = ownership == SlotOwnership.REF || (nestedInstantiated as? BoundTypeArgument)?.ownership == SlotOwnership.REF
        if (nestedInstantiated is BoundTypeArgument) {
            if (nestedInstantiated.variance == TypeVariance.UNSPECIFIED || this.variance == TypeVariance.UNSPECIFIED || nestedInstantiated.variance == this.variance) {
                resultVariance = nestedInstantiated.variance.takeUnless { it == TypeVariance.UNSPECIFIED } ?: variance
                nestedInstantiated = nestedInstantiated.type
            } else if (this.variance == TypeVariance.OUT) {
                resultVariance = TypeVariance.OUT
                nestedInstantiated = this.context.swCtx.getTopType(astNode.span ?: Span.UNKNOWN)
                isNullable = false
            } else {
                resultVariance = TypeVariance.IN
                nestedInstantiated = this.context.swCtx.getBottomType(astNode.span ?: Span.UNKNOWN)
                isNullable = false
            }
        } else if (type.mentionsVariantlyBoundParameterInTypeArguments(context)) {
            if (this.variance == TypeVariance.IN) {
                resultVariance = TypeVariance.IN
                nestedInstantiated = this.context.swCtx.getBottomType(astNode.span ?: Span.UNKNOWN)
                isNullable = false
            } else {
                resultVariance = TypeVariance.OUT
            }
        } else {
            resultVariance = variance
        }

        if (isNullable) {
            nestedInstantiated = NullableTypeReference(nestedInstantiated)
        }

        val keepsOwnership = isRef == (ownership == SlotOwnership.REF)
        val resultAstNode = if (keepAstNode && resultVariance == variance && keepsOwnership) astNode else AstSpecificTypeArgument(resultVariance, nestedInstantiated.asAstReference(), isRef)
        return BoundTypeArgument(this.context, resultAstNode, resultVariance, nestedInstantiated)
    }

    override fun withMutability(mutability: TypeMutability?): BoundTypeReference {
        if (type.mutability == mutability) {
            return this
        }

        return BoundTypeArgument(
            context,
            astNode,
            variance,
            type.withMutability(mutability),
        )
    }

    override fun withMutabilityUnionedWith(mutability: TypeMutability?): BoundTypeReference {
        if (mutability == null || type.mutability == mutability) {
            return this
        }

        return BoundTypeArgument(
            context,
            astNode,
            variance,
            type.withMutabilityUnionedWith(mutability),
        )
    }

    override fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference {
        if (ownership == SlotOwnership.REF) {
            return this
        }
        val limited = type.limitedThrough(carrier)
        return if (limited === type) this else BoundTypeArgument(context, astNode, variance, limited)
    }

    override fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference {
        val mapped = type.withParametersLimitedThrough(parameters, carrier)
        return if (mapped === type) this else BoundTypeArgument(context, astNode, variance, mapped)
    }

    override fun limitedAsTypeArgument(limitToMutability: TypeMutability?): BoundTypeReference {
        if (ownership == SlotOwnership.REF) {
            return this
        }
        val limited = type.limitedAsTypeArgument(limitToMutability)
        return if (limited === type) this else BoundTypeArgument(context, astNode, variance, limited)
    }

    override fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): BoundTypeArgument {
        if (ownership == SlotOwnership.REF) {
            return this
        }
        val newMutability = type.mutability.limitedTo(limitToMutability)
        if (newMutability == type.mutability) {
            return this
        }

        return BoundTypeArgument(
            context,
            astNode,
            variance,
            type.withMutabilityLimitedTo(limitToMutability)
        )
    }

    override fun isDeeplyConst(mayBeRead: Boolean, typeArgumentsMayBeRead: Boolean) = type.isDeeplyConst(mayBeRead, typeArgumentsMayBeRead)

    override fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference {
        return BoundTypeArgument(
            context,
            astNode,
            variance,
            type.withCombinedNullability(nullability),
        )
    }

    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return when (variance) {
            TypeVariance.UNSPECIFIED,
            TypeVariance.OUT -> {
                val common = type.closestCommonSupertypeWith(other)
                // referred elements in common are referred ones, too; e.g. the type a variable is inferred to
                val othersOwnership = (other as? BoundTypeArgument)?.ownership ?: if (other.isNonNullableNothing) ownership else SlotOwnership.OWNED
                if (ownership == SlotOwnership.REF && othersOwnership == SlotOwnership.REF && common !is BoundTypeArgument) {
                    BoundTypeArgument(context, AstSpecificTypeArgument(variance, common.asAstReference(), isRef = true), variance, common)
                } else {
                    common
                }
            }
            TypeVariance.IN -> context.swCtx.any.getBoundReferenceAssertNoTypeParameters(astNode.span ?: Span.UNKNOWN).closestCommonSupertypeWith(other)
        }
    }

    /**
     * Like [closestCommonSupertypeWith], but also respects semantics specific to [BoundTypeArgument]. To be
     * used in [BoundTypeReference.closestCommonSupertypeWith] for parametric types.
     */
    fun intersect(other: BoundTypeArgument): BoundTypeArgument {
        if (this == other) {
            return this
        }

        val resultVariance = when {
            this.variance == TypeVariance.OUT || other.variance == TypeVariance.OUT -> TypeVariance.OUT
            this.variance == TypeVariance.IN || other.variance == TypeVariance.IN -> TypeVariance.IN
            else -> {
                check(this.variance == other.variance && this.variance == TypeVariance.UNSPECIFIED)
                TypeVariance.OUT
            }
        }

        val resultType = when (resultVariance) {
            TypeVariance.IN -> this.type.intersect(other.type)
            // what an in-variant type argument gives out is known no closer than `read Any?`
            TypeVariance.OUT -> if (this.variance == TypeVariance.IN || other.variance == TypeVariance.IN) {
                context.swCtx.getTopType(astNode.span ?: Span.UNKNOWN)
            } else {
                this.type.closestCommonSupertypeWith(other.type)
            }
            TypeVariance.UNSPECIFIED -> error("should never happen, intellij realizes this but not kotlinc")
        }

        return BoundTypeArgument(
            this.context,
            AstSpecificTypeArgument(resultVariance, resultType.asAstReference(), this.ownership == SlotOwnership.REF && (other as? BoundTypeArgument)?.ownership == SlotOwnership.REF),
            resultVariance,
            resultType,
        )
    }

    internal val readType: BoundTypeReference get() = when (variance) {
        TypeVariance.IN -> context.swCtx.getTopType(astNode.span ?: Span.UNKNOWN)
        TypeVariance.OUT,
        TypeVariance.UNSPECIFIED -> type
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> {
        return readType.findMemberVariable(name)
    }

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        return readType.findMemberFunction(name)
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return type.hasSameBaseTypeAs(other)
    }

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        type.collectBaseTypes(into)
    }

    override fun asAstReference(): TypeReference {
        return type.asAstReference()
    }

    override fun toBackendIr(): IrType = type.toBackendIr()

    fun toBackendIrAsTypeArgument(): IrParameterizedType.Argument = IrTypeArgumentImpl(variance.backendIr, type.toBackendIr())

    override fun toString(): String {
        val ownershipPrefix = if (ownership == SlotOwnership.REF) "ref " else ""
        if (variance == TypeVariance.UNSPECIFIED) {
            return ownershipPrefix + type.toString()
        }

        return "$variance $ownershipPrefix$type"
    }

    /**
     * Whether a slot of [other]'s ownership can be referred to as one of this ownership: `owned` promises less than
     * `ref` does, through an `in` or `out` type argument; for a `const` type, the ownership makes no difference.
     */
    internal fun ownershipAccepts(other: BoundTypeArgument, exactly: Boolean): Boolean {
        if (ownership == other.ownership || (type.isDeeplyConst() && other.type.isDeeplyConst())) {
            return true
        }
        return !exactly && ownership == SlotOwnership.OWNED
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is BoundTypeArgument) return false

        if (variance != other.variance) return false
        if (type != other.type) return false
        if (ownership != other.ownership && !type.isDeeplyConst()) return false

        return true
    }

    override fun hashCode(): Int {
        var result = variance.hashCode()
        result = 31 * result + type.hashCode()
        return result
    }
}

private class IrTypeArgumentImpl(
    override val variance: IrTypeVariance,
    override val type: IrType
) : IrParameterizedType.Argument {
    override fun toString() = "${variance.name.lowercase()} $type"

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is IrTypeArgumentImpl) return false

        if (variance != other.variance) return false
        if (type != other.type) return false

        return true
    }

    override fun hashCode(): Int {
        var result = variance.hashCode()
        result = 31 * result + type.hashCode()
        return result
    }
}

/**
 * Like [BoundTypeReference.instantiateAllParameters], but for the type of values written to a reference of this type:
 * `Box<T>` with `T` bound to `out A` might be a `Box<B>` or a `Box<C>`, only `Nothing` fits all of them.
 */
fun BoundTypeReference.instantiateAllParametersForWriting(context: TypeUnification): BoundTypeReference {
    if (!mentionsVariantlyBoundParameterInTypeArguments(context)) {
        return instantiateAllParameters(context)
    }

    // null only where the member is nullable whatever the object: `Box<P>? & Q` with Q bound to `out B?` might be a `Box<A> & B`
    val bottomType = this.context.swCtx.getBottomType(span ?: Span.UNKNOWN)
    return if (this is NullableTypeReference) NullableTypeReference(bottomType) else bottomType
}

/**
 * The type a value of this type reads as, where it is a type argument: `out A` as `A`, `in A` as the top type
 */
fun BoundTypeReference.asReadType(): BoundTypeReference = when {
    this is BoundTypeArgument -> readType
    this is NullableTypeReference && nested is BoundTypeArgument -> NullableTypeReference((nested as BoundTypeArgument).readType)
    else -> this
}

private fun BoundTypeReference.mentionsVariantlyBoundParameter(context: TypeUnification): Boolean = when (this) {
    is GenericTypeReference -> context.bindsVariantly(parameter)
    is TypeVariable -> context.bindsVariantly(parameter)
    is RootResolvedTypeReference -> arguments.orEmpty().any { it.mentionsVariantlyBoundParameter(context) }
    is NullableTypeReference -> nested.mentionsVariantlyBoundParameter(context)
    is BoundTypeArgument -> type.mentionsVariantlyBoundParameter(context)
    is BoundIntersectionTypeReference -> components.any { it.mentionsVariantlyBoundParameter(context) }
    is BoundUnionTypeReference -> components.any { it.mentionsVariantlyBoundParameter(context) }
    else -> false
}

private fun BoundTypeReference.mentionsVariantlyBoundParameterInTypeArguments(context: TypeUnification): Boolean = when (this) {
    is RootResolvedTypeReference -> arguments.orEmpty().any { it.mentionsVariantlyBoundParameter(context) }
    is NullableTypeReference -> nested.mentionsVariantlyBoundParameterInTypeArguments(context)
    is BoundIntersectionTypeReference -> components.any { it.mentionsVariantlyBoundParameterInTypeArguments(context) }
    is BoundUnionTypeReference -> components.any { it.mentionsVariantlyBoundParameterInTypeArguments(context) }
    else -> false
}

private fun TypeUnification.bindsVariantly(parameter: BoundTypeParameter): Boolean {
    if (!binds(parameter)) {
        return false
    }
    val binding = getFinalValueFor(parameter)
    return binding is BoundTypeArgument && binding.variance != TypeVariance.UNSPECIFIED
}
