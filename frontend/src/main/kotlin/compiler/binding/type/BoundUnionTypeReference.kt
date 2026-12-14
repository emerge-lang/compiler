package compiler.binding.type

import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.AstUnionType
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.simplifiableUnionType
import compiler.lexer.Operator
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType

/**
 * `A | B`: every value of this type is a value of (at least) one of the [components].
 *
 * Nested unions are flattened, so no component is a union itself. No component is a [NullableTypeReference] either:
 * if one is written nullable, the union as a whole is nullable instead (`A | B?` is `(A | B)?`), see [ofComponents].
 * A component can still be nullable without being written so, e.g. `A | P` with `P : Any?`. That component is kept as
 * it is, so that the union is nullable exactly if the type argument for `P` is.
 */
class BoundUnionTypeReference private constructor(
    override val context: CTContext,
    val astNode: AstUnionType?,
    val components: List<BoundTypeReference>,
) : BoundTypeReference {
    init {
        check(components.size >= 2) { "a union has at least two components" }
        check(components.none { it.unionedComponents().size > 1 }) { "the components of a union are flattened in ${Companion::ofComponents.name}" }
        check(components.none { it is NullableTypeReference }) { "the nullability of a union is decided in ${Companion::ofComponents.name}" }
    }

    override val span = astNode?.span ?: components.firstNotNullOfOrNull { it.span }
    override val isNullable get() = components.any { it.isNullable }

    /** the mutability that all the components share, e.g. `read` for `mut A | const B` */
    override val mutability: TypeMutability = components.asSequence().map { it.mutability }.reduce(TypeMutability::union)
    override val assignmentMutability: TypeMutability = components.asSequence().map { it.assignmentMutability }.reduce(TypeMutability::union)
    override val simpleName get() = components.joinToString(separator = " ${Operator.PIPE.text} ", transform = { it.simpleName ?: it.toString() })
    override val isNonNullableNothing get() = components.all { it.isNonNullableNothing }

    override val baseTypeOfLowerBound by lazy {
        BoundBaseType.closestCommonSupertypeOf(components.map { it.baseTypeOfLowerBound })
    }

    /**
     * The members of a union are the members that all components have, which are the members of the closest common
     * supertype of the components.
     */
    private val commonSupertype: BoundTypeReference by lazy {
        components
            .map { if (it is TypeVariable) it.asGeneric else it }
            .reduce { carry, component -> carry.closestCommonSupertypeWith(component) }
    }

    override val isPartiallyUnresolved get() = components.any { it.isPartiallyUnresolved }
    override val mentionsTypeVariables: Boolean get() = components.any { it.mentionsTypeVariables }
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = components.any { it.mentionsTypeVariable(parameter) }
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = components.any { it.mentionsTypeParameter(parameter) }
    override val mentionsTypeParameters: Boolean get() = components.any { it.mentionsTypeParameters }
    // if one component is always read, so is the mutability of the union, regardless of the other components
    override val isReadInAllInstantiations: Boolean get() = components.any { it.isReadInAllInstantiations }
    // if any component is generic, the mutability of the union depends on the instantiation
    override val isOrIntersectsGenericTypeReference: Boolean get() = components.any { it.isOrIntersectsGenericTypeReference }
    override val isErroneous get()= components.any { it.isErroneous }
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>) = components.any { it.mayBeTokenUnless(nonTokenParameters) }

    override val inherentTypeBindings: TypeUnification get() = commonSupertype.inherentTypeBindings

    override fun defaultMutabilityTo(mutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.defaultMutabilityTo(mutability) }
    }

    override fun withMutability(mutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.withMutability(mutability) }
    }

    override fun withMutabilityUnionedWith(mutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.withMutabilityUnionedWith(mutability) }
    }

    override fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.withMutabilityLimitedTo(limitToMutability) }
    }

    override fun withMutabilityParameter(parameter: BoundTypeReference): BoundTypeReference {
        return mapComponents { it.withMutabilityParameter(parameter) }
    }

    override fun withTypeArgumentsLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.withTypeArgumentsLimitedTo(limitToMutability) }
    }

    override fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference {
        return mapComponents { it.limitedThrough(carrier) }
    }

    override fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference {
        return mapComponents { it.withParametersLimitedThrough(parameters, carrier) }
    }

    override fun limitedAsTypeArgument(limitToMutability: TypeMutability?): BoundTypeReference {
        return mapComponents { it.limitedAsTypeArgument(limitToMutability) }
    }

    override fun isDeeplyConst(mayBeRead: Boolean, typeArgumentsMayBeRead: Boolean) = components.all { it.isDeeplyConst(mayBeRead, typeArgumentsMayBeRead) }
    override fun holdsOnlyConst() = components.all { it.holdsOnlyConst() }
    override fun isTokenByBaseType() = components.all { it.isTokenByBaseType() }
    override val cannotChangeThrough get() = components.all { it.cannotChangeThrough }
    override fun firstTypeArgumentNotCheckableAtRuntime() = components.firstNotNullOfOrNull { it.firstTypeArgumentNotCheckableAtRuntime() }

    override fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference {
        return when (nullability) {
            TypeReference.Nullability.UNSPECIFIED -> this
            TypeReference.Nullability.NOT_NULLABLE -> if (isNullable) mapComponents { it.withCombinedNullability(nullability) } else this
            TypeReference.Nullability.NULLABLE -> NullableTypeReference(this)
        }
    }

    override fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis) {
        components.forEach { it.validate(forUsage, diagnosis) }

        if (astNode != null) {
            val simplified = simplify()
            if (simplified !== this) {
                diagnosis.simplifiableUnionType(astNode, simplified)
            }
        }
    }

    /**
     * For a union, the closest common supertype is precise: it is the union of both types. That union may be a token
     * if either of the types may be one.
     */
    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return ofComponents(context, null, components + other.unionedComponents(), simplify = true)
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeReference {
        return mapComponents { it.withTypeVariables(variables) }
    }

    override fun unify(
        assigneeType: BoundTypeReference,
        assignmentLocation: Span,
        carry: TypeUnification,
    ): TypeUnification {
        return when (assigneeType) {
            // every component of the assignee has to be assignable to this union
            is BoundUnionTypeReference -> assigneeType.flippedUnify(this, assignmentLocation, carry)
            is TypeVariable -> assigneeType.flippedUnify(this, assignmentLocation, carry)
            is ErroneousType -> unify(assigneeType.asNothing, assignmentLocation, carry)
            is BoundIntersectionTypeReference -> {
                // the intersection is a subtype of this union if any of its components is, e.g. `(A | B) & C` is a
                // subtype of `A | B`. If none is, one component of this union may still accept the whole intersection
                val viaComponent = assigneeType.flippedUnify(this, assignmentLocation, carry) { "" }
                if (viaComponent.getErrorsNotIn(carry).none()) viaComponent else unifyWithComponents(assigneeType, assignmentLocation, carry)
            }
            is NullableTypeReference -> {
                if (!isNullable) {
                    return carry.plusDiagnostic(
                        ValueNotAssignableDiagnostic(this, assigneeType, "cannot assign a possibly null value to a non-null reference", assignmentLocation)
                    )
                }
                unifyWithComponents(assigneeType, assignmentLocation, carry)
            }
            is RootResolvedTypeReference,
            is GenericTypeReference,
            is BoundTypeArgument -> unifyWithComponents(assigneeType, assignmentLocation, carry)
        }
    }

    /**
     * Unifies [assigneeType] with the first component that accepts it. Components that are type variables are tried
     * last: they would accept any type, and would then get inferred more narrowly than necessary.
     */
    private fun unifyWithComponents(assigneeType: BoundTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification {
        val (varComponents, nonVarComponents) = components.partition { it is TypeVariable }
        for (component in nonVarComponents + varComponents) {
            val candidate = component.unify(assigneeType, assignmentLocation, carry)
            if (candidate.getErrorsNotIn(carry).none()) {
                return candidate
            }
        }

        return carry.plusDiagnostic(ValueNotAssignableDiagnostic(
            this,
            assigneeType,
            "no component of $this takes a value of type $assigneeType",
            assignmentLocation,
        ))
    }

    /**
     * Unifies [targetType] with each of the components, as all of them must be assignable to it.
     */
    fun flippedUnify(
        targetType: BoundTypeReference,
        assignmentLocation: Span,
        carry: TypeUnification,
    ): TypeUnification {
        var innerCarry = carry
        for (component in components) {
            val withComponent = targetType.unify(component, assignmentLocation, innerCarry)
            val error = withComponent.getErrorsNotIn(innerCarry).firstOrNull()
            if (error != null) {
                val reason = (error as? ValueNotAssignableDiagnostic)?.reason?.let { ": $it" } ?: ""
                return innerCarry.plusDiagnostic(ValueNotAssignableDiagnostic(
                    targetType,
                    this,
                    "the component $component of $this is not a subtype of $targetType$reason",
                    assignmentLocation,
                ))
            }
            innerCarry = withComponent
        }

        return innerCarry
    }

    override fun instantiateAllParameters(context: TypeUnification): BoundTypeReference {
        return unionMappedComponents { it.instantiateAllParameters(context) }
    }

    override fun instantiateFreeVariables(context: TypeUnification): BoundTypeReference {
        return unionMappedComponents { it.instantiateFreeVariables(context) }
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return components.all { it.hasSameBaseTypeAs(other) }
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> = commonSupertype.findMemberVariable(name)

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> = commonSupertype.findMemberFunction(name)

    override fun possibleRuntimeTypes(): PossibleRuntimeTypes {
        val ofComponents = components.map {
            when (val possible = it.possibleRuntimeTypes()) {
                is PossibleRuntimeTypes.Open -> return possible
                is PossibleRuntimeTypes.Closed -> possible
            }
        }
        return PossibleRuntimeTypes.Closed(
            ofComponents.flatMapTo(LinkedHashSet()) { it.classes },
            ofComponents.any { it.includesNull },
        )
    }

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        components.forEach { it.collectBaseTypes(into) }
    }

    override fun asAstReference(): AstUnionType {
        if (astNode != null) {
            return astNode
        }

        val astComponents = components.map { it.asAstReference() }
        // the components can come from different source files, there can't be a span over all of them then
        val spans = astComponents.mapNotNull { it.span }.takeIf { spans -> spans.map { it.sourceFile }.distinct().size == 1 }
        return AstUnionType(astComponents, spans?.let { Span.range(*it.toTypedArray()) } ?: Span.UNKNOWN)
    }

    /**
     * @return an equivalent type with fewer components, if possible: components that are subtypes of another component
     * are removed (`A | Nothing` is `A`, `A | Any` is `Any`). May return `this`.
     */
    fun simplify(): BoundTypeReference {
        val newComponents = simplifyComponents() ?: return this
        newComponents.singleOrNull()?.let { return it }
        return BoundUnionTypeReference(context, null, newComponents)
    }

    /**
     * Removes the components that are subtypes of another component, exactly as they are. E.g. with `B : A`,
     * `read B | read A` becomes `read A`, but `mut A | read B` stays as it is: `read A` would also include the values
     * that are neither `mut` nor a `B`.
     * @return `null` if no component can be removed
     */
    private fun simplifyComponents(): List<BoundTypeReference>? {
        val newComponents = components.toMutableList()
        var anyRemoved = false
        var subIndex = 0
        subs@while (subIndex < newComponents.size) {
            val sub = newComponents[subIndex]
            if (!sub.mentionsTypeVariables) {
                for (superIndex in newComponents.indices) {
                    val superComponent = newComponents[superIndex]
                    if (superIndex == subIndex || superComponent.mentionsTypeVariables) {
                        continue
                    }
                    if (sub isAssignableTo superComponent) {
                        newComponents.removeAt(subIndex)
                        anyRemoved = true
                        continue@subs
                    }
                }
            }
            subIndex++
        }

        return if (anyRemoved) newComponents else null
    }

    /**
     * @return the union of the components, each transformed by [componentTransform]; `this` if none changed
     */
    private inline fun mapComponents(componentTransform: (BoundTypeReference) -> BoundTypeReference): BoundTypeReference {
        val mappedComponents = components.map(componentTransform)
        if (mappedComponents == components) {
            return this
        }

        return ofComponents(context, null, mappedComponents)
    }

    /**
     * Like [mapComponents], for instantiating type parameters. If a component gets instantiated to a variant type
     * argument, the result is a type argument, too: `out`, unless all are invariant. An `in`-variant component gives
     * no information about the values that can be read, so it becomes `read Any?`.
     */
    private inline fun unionMappedComponents(componentTransform: (BoundTypeReference) -> BoundTypeReference): BoundTypeReference {
        val mappedComponents = components.map(componentTransform)
        if (mappedComponents == components) {
            return this
        }

        if (mappedComponents.none { it is BoundTypeArgument }) {
            return ofComponents(context, null, mappedComponents, simplify = true)
        }

        val allInvariant = mappedComponents.all { it !is BoundTypeArgument || it.variance == TypeVariance.UNSPECIFIED }
        val variance = if (allInvariant) TypeVariance.UNSPECIFIED else TypeVariance.OUT
        val type = mappedComponents
            .map { component ->
                when {
                    component !is BoundTypeArgument -> component
                    component.variance == TypeVariance.IN -> context.swCtx.getTopType(component.span ?: Span.UNKNOWN)
                    else -> component.type
                }
            }
            .let { ofComponents(context, null, it, simplify = true) }
        if (variance == TypeVariance.UNSPECIFIED) {
            return type
        }

        return BoundTypeArgument(context, AstSpecificTypeArgument(variance, type.asAstReference()), variance, type)
    }

    private val _backendIr by lazy {
        val simplified = this.simplify()
        if (simplified !== this) {
            return@lazy simplified.toBackendIr()
        }

        IrUnionTypeImpl(
            components.map { it.toBackendIr() },
            this.isNullable,
            this.mutability.toBackendIr(),
        )
    }
    override fun toBackendIr(): IrType {
        return _backendIr
    }

    override fun toString() = components.joinToString(
        separator = " ${Operator.PIPE.text} ",
        transform = { component ->
            // & binds tighter than |, so the parentheses aren't necessary; they make it easier to read
            if (component is BoundIntersectionTypeReference) "($component)" else component.toString()
        },
    )

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is BoundUnionTypeReference) return false

        return this.components == other.components
    }

    override fun hashCode(): Int {
        return components.hashCode()
    }

    companion object {
        /**
         * @return the union of [components], with nested unions flattened. If any component is a
         * [NullableTypeReference], the nullability is moved to the union as a whole. If only one component remains,
         * that component.
         */
        fun ofComponents(
            context: CTContext,
            ref: AstUnionType?,
            components: List<BoundTypeReference>,
            simplify: Boolean = false,
        ): BoundTypeReference {
            val flatComponents = components.flatMap { it.unionedComponents() }
            flatComponents.singleOrNull()?.let { return it }
            check(flatComponents.isNotEmpty()) { "a union has at least one component" }

            val isNullable = flatComponents.any { it is NullableTypeReference }
            var union: BoundTypeReference = BoundUnionTypeReference(
                context,
                ref,
                if (isNullable) flatComponents.map { it.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE) } else flatComponents,
            )
            if (simplify) {
                union = (union as BoundUnionTypeReference).simplify()
            }
            return if (isNullable) union.withCombinedNullability(TypeReference.Nullability.NULLABLE) else union
        }

        /**
         * @return the components if this is a union, each made nullable if the union is; otherwise just this type.
         * The union of the returned types is equivalent to this type.
         */
        fun BoundTypeReference.unionedComponents(): List<BoundTypeReference> = when (this) {
            is BoundUnionTypeReference -> components
            is NullableTypeReference -> when (nested) {
                is BoundUnionTypeReference -> nested.components.map { it.withCombinedNullability(TypeReference.Nullability.NULLABLE) }
                else -> listOf(this)
            }
            else -> listOf(this)
        }
    }
}

private class IrUnionTypeImpl(
    override val components: List<IrType>,
    override val isNullable: Boolean,
    override val mutability: IrTypeMutability,
) : IrUnionType {
    override fun asNullable(): IrType {
        if (isNullable) {
            return this
        }
        return IrUnionTypeImpl(
            components.map { it.asNullable() },
            true,
            mutability,
        )
    }
}
