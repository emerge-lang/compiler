package compiler.binding.type

import compiler.ast.type.*
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.binding.type.BoundUnionTypeReference.Companion.unionedComponents
import compiler.diagnostic.*
import compiler.lexer.Operator
import compiler.lexer.Span
import compiler.util.twoElementPermutationsUnordered
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability

class BoundIntersectionTypeReference private constructor(
    override val context: CTContext,
    val astNode: AstIntersectionType?,
    val components: List<BoundTypeReference>,
) : BoundTypeReference {
    init {
        // a type variable can't be made non-null (TypeVariable.withCombinedNullability), so beside a non-null component it stays as it is
        check(components.none { it.isNullable && it !is TypeVariable } || (components.all { it.isNullable } && !components.all { it is NullableTypeReference })) {
            "the nullability of an intersection is decided in ${Companion::ofComponents.name}"
        }
    }

    override val span = astNode?.span
    override val isNullable get()= components.all { it.isNullable }
    override val mutability: TypeMutability = if (components.any { it.isOfConstClass }) {
        TypeMutability.IMMUTABLE
    } else {
        components.asSequence().map { it.mutability }.reduce(TypeMutability::intersect)
    }
    private val isEffectivelyBottom by lazy { simplifyIsEffectivelyBottomType(components) }
    override val assignmentMutability get() = mutabilityOfComponents(components)
    override val simpleName get()= components.joinToString(separator = " ${Operator.AMPERSAND.text} ", transform = { it.simpleName ?: it.toString() })
    override val isNonNullableNothing by lazy {
        components.any { it.isNonNullableNothing } || isEffectivelyBottom
    }

    override val baseTypeOfLowerBound by lazy {
        BoundBaseType.closestCommonSupertypeOf(components.map { it.baseTypeOfLowerBound })
    }

    override val isPartiallyUnresolved get()= components.any { it.isPartiallyUnresolved }

    override val mentionsTypeVariables: Boolean get() = components.any { it.mentionsTypeVariables }
    override fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean = components.any { it.mentionsTypeVariable(parameter) }
    override fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean = components.any { it.mentionsTypeParameter(parameter) }
    override val mentionsTypeParameters: Boolean get() = components.any { it.mentionsTypeParameters }
    override val isReadInAllInstantiations: Boolean get() = mutability == TypeMutability.READONLY && components.all { it.isReadInAllInstantiations }
    override val isOrIntersectsGenericTypeReference: Boolean get() = components.any { it.isOrIntersectsGenericTypeReference }
    override val isErroneous get()= components.any { it.isErroneous }
    // one component that cannot be a token decides it
    override fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>) = components.all { it.mayBeTokenUnless(nonTokenParameters) }

    override val inherentTypeBindings: TypeUnification by lazy {
        components.asSequence()
            .map { it.inherentTypeBindings }
            .fold(TypeUnification.EMPTY) { carry, bindings ->
                carry.mergedWith(bindings) { param, firstCome, _, diagnosis ->
                    val sourceType = components.first { c -> c.inherentTypeBindings.bindings.any { (cParam, _) -> param == cParam} }
                    diagnosis.illegalIntersectionType(this, "A single base type can only occur once in an intersection type, ${sourceType.baseTypeOfLowerBound} is mentioned more than once.")
                    firstCome
                }
            }
    }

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
    override fun holdsOnlyConst() = components.any { it.holdsOnlyConst() }
    override fun isTokenByBaseType() = components.all { it.isTokenByBaseType() }
    override val canChangeThrough get() = components.any { it.canChangeThrough }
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
        inherentTypeBindings.diagnosticsForReporting().forEach(diagnosis::add)

        if (astNode != null && !isPartiallyUnresolved) {
            val simplified = simplify()
            if (simplified !== this) {
                diagnosis.simplifiableIntersectionType(astNode, simplified)
            }
        }

        components
            .flatMap { it.asRootResolvedComponents() }
            .map { it.baseType.superTypes.preprocessedInheritanceTree.translateForSubtype(it) }
            .let { partialTrees -> PartialPreprocessedInheritanceTree.merge(partialTrees, emptySet()) }
            .inconsistentBindings
            .forEach { (baseType, param), inconsistentArgs ->
                diagnosis.inconsistentTypeArgumentsOnDiamondInheritance(baseType, param, inconsistentArgs, span ?: Span.UNKNOWN)
            }
    }

    override fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference {
        return intersectMappedComponents { it.closestCommonSupertypeWith(other) }
    }

    override fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeReference {
        return mapComponents { it.withTypeVariables(variables) }
    }

    override fun unify(
        assigneeType: BoundTypeReference,
        assignmentLocation: Span,
        carry: TypeUnification,
    ): TypeUnification {
        if (assigneeType is NullableTypeReference && !this.isNullable) {
            return carry.plusDiagnostic(
                ValueNotAssignableDiagnostic(this, assigneeType, "cannot assign a possibly null value to a non-null reference", assignmentLocation)
            )
        }
        // a nullable assignee is left to the components, which keep their nullability
        when (assigneeType) {
            is TypeVariable -> return assigneeType.flippedUnify(this, assignmentLocation, carry)
            is ErroneousType -> return unify(assigneeType.asNothing, assignmentLocation, carry)
            else -> {
                /*
                one would think that this is just a case of unifying each component with the assignee. But there's more
                to it:
                Say this is an intersection of some type T and an unbound type variable _V, and assigneeType is also a variant
                of T. In that case, the naive approach would also unify _V with T. That's not necessarily incorrect,
                but it forces the binding for _V into a needlessly narrow corner, possibly preventing the unification
                from succeeding.
                Hence: this code sees types not as a set of possible values, but a set of promises a value makes to
                its users (effectively the inverse of the traditional concept of a type). And then, before unifying with
                the variable parts of the compound type, the promises already covered by the non-variable parts of the
                intersection are subtracted from the assigneeType. In a way, this improves the S/N ratio of the assigneeType
                before it is unified with the type variables.
                 */
                val (varComponents, nonVarComponents) = components.partition { it is TypeVariable }
                val carry2 = nonVarComponents.fold(carry) { innerCarry, component ->
                    component.unify(assigneeType, assignmentLocation, innerCarry)
                }
                var fullyCoveringComponent: BoundTypeReference? = null
                var carry3: TypeUnification = carry2
                for (nonVarComponent in nonVarComponents) {
                    val carry3candidate = nonVarComponent.unify(assigneeType, assignmentLocation, carry2)
                    if (carry3candidate.getErrorsNotIn(carry2).none()) {
                        fullyCoveringComponent = nonVarComponent
                        carry3 = carry3candidate
                        break
                    }
                }
                // null isn't covered by any one component: where a nullable assignee gets here, each must take null
                val newAssignee = if (fullyCoveringComponent == null) assigneeType else {
                    context.swCtx.any
                        .getBoundReferenceAssertNoTypeParameters(components.firstNotNullOfOrNull { it.span } ?: Span.UNKNOWN)
                        .withMutability(assigneeType.mutability.intersect(fullyCoveringComponent.mutability))
                        .withCombinedNullability(if (assigneeType.isNullable) TypeReference.Nullability.NULLABLE else TypeReference.Nullability.UNSPECIFIED)
                }
                return varComponents.fold(carry3) { innerCarry, component ->
                    val withCoveredSubtracted = component.unify(newAssignee, assignmentLocation, innerCarry)
                    if (newAssignee === assigneeType || withCoveredSubtracted.getErrorsNotIn(innerCarry).none()) {
                        withCoveredSubtracted
                    } else {
                        // the variable may be bound already, too narrowly for what is subtracted
                        component.unify(assigneeType, assignmentLocation, innerCarry)
                    }
                }
            }
        }
    }

    fun flippedUnify(
        targetType: BoundTypeReference,
        assignmentLocation: Span,
        carry: TypeUnification,
        reason: () -> String,
    ): TypeUnification {
        if (isEffectivelyBottom) {
            return carry
        }

        // Where this intersection cannot be a token as a whole (own Animal & NonToken), the value may freeze, though
        // a component alone (own Animal) doesn't say so. So such a component is also tried as the const it can become.
        val candidates = if (mayBeToken) components.asSequence() else components.asSequence().flatMap { component ->
            if (component.assignmentMutability == TypeMutability.OWN && component.mayBeToken) {
                sequenceOf(component, component.withMutability(TypeMutability.IMMUTABLE))
            } else {
                sequenceOf(component)
            }
        }
        return candidates
            .map { targetType.unify(it, assignmentLocation, carry) }
            .filter { it.getErrorsNotIn(carry).none() }
            .firstOrNull()
            ?: carry.plusDiagnostic(ValueNotAssignableDiagnostic(
                targetType,
                this,
                reason(),
                assignmentLocation,
            ))
    }

    override fun instantiateAllParameters(context: TypeUnification): BoundTypeReference {
        return intersectMappedComponents { it.instantiateAllParameters(context) }
    }

    override fun instantiateFreeVariables(context: TypeUnification): BoundTypeReference {
        return intersectMappedComponents { it.instantiateFreeVariables(context) }
    }

    override fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean {
        return components.any { it.hasSameBaseTypeAs(other) }
    }

    override fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> {
        return components
            .flatMap { it.findMemberVariable(name) }
            .toSet()
    }

    override fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        return components.flatMap { it.findMemberFunction(name) }
    }

    override fun collectBaseTypes(into: MutableSet<BoundBaseType>) {
        components.forEach { it.collectBaseTypes(into) }
    }

    override fun asAstReference(): AstIntersectionType {
        if (astNode != null) {
            return astNode
        }

        val astComponents = components.map { it.asAstReference() as NamedTypeReference }
        // components can come from different source files, of which there is no range
        val spans = astComponents.mapNotNull { it.span }.takeIf { spans -> spans.map { it.sourceFile }.distinct().size == 1 }
        return AstIntersectionType(astComponents, spans?.let { Span.range(*it.toTypedArray()) } ?: Span.UNKNOWN)
    }

    /**
     * @return [BoundIntersectionTypeReference] that represent the same type as `this`, but using fewer [components] if
     * possible. May return `this`.
     */
    fun simplify(): BoundTypeReference {
        val newComponents = simplifyComponents(components, context) ?: return this
        newComponents.singleOrNull()?.let { return it }
        return ofComponents(context, null, newComponents)
    }

    private inline fun mapComponents(crossinline componentTransform: (BoundTypeReference) -> BoundTypeReference): BoundTypeReference {
        val mappedComponents = ArrayList<BoundTypeReference>(components.size)
        var anyChanged = false
        for (component in components) {
            val newComponent = componentTransform(component)
            mappedComponents.add(newComponent)
            if (newComponent !== component && newComponent != component) {
                anyChanged = true
            }
        }
        if (!anyChanged) {
            mappedComponents.clear()
            return this
        }

        val commonMutability = mutabilityOfComponents(mappedComponents)
        val mutabilityAdjustedComponents = mappedComponents.map { it.withMutability(commonMutability) }

        val mapped = BoundIntersectionTypeReference(
            context,
            astNode,
            mutabilityAdjustedComponents,
        )
        if (mapped.mayBeToken && mappedComponents.any { !it.mayBeToken }) {
            // see ofComponents
            return mapped.asNoToken()
        }
        return mapped
    }

    /**
     * @return the intersection of the components, each transformed by [componentTransform]; `this` if none changed
     */
    private inline fun intersectMappedComponents(componentTransform: (BoundTypeReference) -> BoundTypeReference): BoundTypeReference {
        val mappedComponents = components.map(componentTransform)
        if (mappedComponents == components) {
            return this
        }

        if (mappedComponents.none { it is BoundTypeArgument }) {
            return ofComponents(context, null, mappedComponents.flatMap { it.intersectedComponents() }, simplify = true)
        }

        // a component instantiated to a variant type argument makes the intersection one: out where any component
        // is, as it may be Nothing, the in-variant ones reading as the top type; in otherwise, taking what each takes
        val variances = mappedComponents.mapNotNull { (it as? BoundTypeArgument)?.variance }
        val variance = when {
            TypeVariance.OUT in variances -> TypeVariance.OUT
            TypeVariance.IN in variances -> TypeVariance.IN
            else -> TypeVariance.UNSPECIFIED
        }
        val type = mappedComponents
            .filterNot { variance == TypeVariance.OUT && it is BoundTypeArgument && it.variance == TypeVariance.IN }
            .map { if (it is BoundTypeArgument) it.type else it }
            .let { ofComponents(context, null, it.flatMap { c -> c.intersectedComponents() }, simplify = true) }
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

        IrIntersectionTypeImpl(
            components.map { it.toBackendIr() },
            this.isNullable,
            this.mutability.toBackendIr(),
        )
    }
    override fun toBackendIr(): IrType {
        return _backendIr
    }

    override fun toString() = toString(false)

    fun toString(nullableComponents: Boolean): String {
        return components.joinToString(
            prefix = when (mutability) {
                TypeMutability.READONLY -> ""
                else -> "$mutability "
            },
            transform = { component ->
                val componentForToString = if (nullableComponents) NullableTypeReference(component) else component
                val asStringWithMutability = componentForToString.toString()
                asStringWithMutability.removePrefix(component.mutability.toString()).trim()
            },
            separator = " ${Operator.AMPERSAND.text} ",
        )
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is BoundIntersectionTypeReference) return false

        if (this.components != other.components) return false
        return true
    }

    override fun hashCode(): Int {
        return components.hashCode()
    }

    companion object {
        fun ofComponents(
            context: CTContext,
            ref: AstIntersectionType?,
            components: List<BoundTypeReference>,
            simplify: Boolean = false,
        ): BoundTypeReference {
            components.singleOrNull()?.let { return it }

            // distribute over union components: `(A | B) & C` is `(A & C) | (B & C)`. So an intersection never
            // contains a union
            val unionIndex = components.indexOfFirst { it.unionedComponents().size > 1 }
            if (unionIndex >= 0) {
                val alternatives = components[unionIndex].unionedComponents().map { alternative ->
                    // the alternative may be a (nullable) intersection itself, which needs to be flattened
                    val withAlternative = components.toMutableList()
                    withAlternative.removeAt(unionIndex)
                    withAlternative.addAll(unionIndex, alternative.intersectedComponents())
                    ofComponents(context, null, withAlternative, simplify)
                }
                return BoundUnionTypeReference.ofComponents(context, null, alternatives, simplify)
            }

            val intersection = ofComponentsKeepingMutabilities(context, ref, components, simplify)
            if (intersection.mayBeToken && components.any { !it.mayBeToken }) {
                // the components take the mutability they have in common, and a const one, which is no token for
                // being const, becomes own with a mut one. That the value is no token must not get lost with it.
                return intersection.asNoToken()
            }
            return intersection
        }

        private fun ofComponentsKeepingMutabilities(
            context: CTContext,
            ref: AstIntersectionType?,
            components: List<BoundTypeReference>,
            simplify: Boolean,
        ): BoundTypeReference {
            val nullability = nullabilityOfComponents(components)
            val mutability = mutabilityOfComponents(components)
            var intersection: BoundTypeReference = BoundIntersectionTypeReference(
                context,
                ref,
                components.map {
                    it
                        .withCombinedNullability(if (nullability == TypeReference.Nullability.UNSPECIFIED) nullability else TypeReference.Nullability.NOT_NULLABLE)
                        .withMutability(mutability)
                },
            )
            if (simplify) {
                intersection = (intersection as BoundIntersectionTypeReference).simplify()
            }
            return if (nullability == TypeReference.Nullability.NULLABLE) NullableTypeReference(intersection) else intersection
        }

        /**
         * [TypeReference.Nullability.UNSPECIFIED] where the components keep their nullability, see [BoundIntersectionTypeReference]
         */
        private fun nullabilityOfComponents(components: Iterable<BoundTypeReference>): TypeReference.Nullability = when {
            components.any { !it.isNullable } -> TypeReference.Nullability.NOT_NULLABLE
            components.all { it is NullableTypeReference } -> TypeReference.Nullability.NULLABLE
            else -> TypeReference.Nullability.UNSPECIFIED
        }
        private fun mutabilityOfComponents(components: Iterable<BoundTypeReference>): TypeMutability = components.asSequence().map { it.assignmentMutability }.reduce(TypeMutability::intersect)

        /**
         * @return the type that represents the union of `this` and [other]. In the general case,
         * this is an instance of [BoundIntersectionTypeReference] holding `this` and [other]. However, this
         * method should try to simplify. The simplification will make error messages much easier to
         * digest (and probably helps debugging). E.g.:
         *
         * | input type            | simplification |
         * |-----------------------|----------------|
         * |`mut T & read Any`     | `mut T`        |
         * |`mut T & const T`      | `own T`  |
         * |`read T & const Any`   | `mut T`        |
         */
        fun BoundTypeReference.intersect(other: BoundTypeReference): BoundTypeReference {
            when (this) {
                is BoundTypeArgument -> {
                    val compoundVariance = when(other) {
                        is BoundTypeArgument -> variance.intersect(other.variance)
                        else -> variance
                    }
                    val intersectionType = type.intersect(other).let {
                        (it as? BoundIntersectionTypeReference)?.simplify() ?: it
                    }
                    return BoundTypeArgument(
                        context,
                        AstSpecificTypeArgument(compoundVariance, intersectionType.asAstReference(), ownership == SlotOwnership.REF),
                        compoundVariance,
                        intersectionType,
                    )
                }
                is BoundIntersectionTypeReference,
                is BoundUnionTypeReference,
                is GenericTypeReference,
                is RootResolvedTypeReference,
                is NullableTypeReference,
                is TypeVariable,
                is ErroneousType, -> {
                    return ofComponents(context, null, this.intersectedComponents() + other.intersectedComponents(), true)
                }
            }
        }

        /**
         * @return this type, of values that are no tokens: itself if it cannot be one ([mayBeToken]), its intersection
         * with `NonToken` otherwise.
         */
        fun BoundTypeReference.asNoToken(): BoundTypeReference {
            if (!mayBeToken || this is ErroneousType) {
                return this
            }
            if (this is BoundTypeArgument) {
                // the argument stays one, of the narrowed type
                val narrowedType = type.asNoToken()
                return BoundTypeArgument(context, AstSpecificTypeArgument(variance, narrowedType.asAstReference(), ownership == SlotOwnership.REF), variance, narrowedType)
            }

            var nonToken: BoundTypeReference = context.swCtx.nonToken.getBoundReferenceAssertNoTypeParameters(span ?: Span.UNKNOWN)
            if (isNullable) {
                nonToken = nonToken.withCombinedNullability(TypeReference.Nullability.NULLABLE)
            }
            return ofComponents(context, null, this.intersectedComponents() + nonToken, true)
        }

        /**
         * The components of the intersection this type is, each nullable iff this type is; this type alone otherwise.
         * Intersecting all of them amounts to intersecting this type.
         */
        private fun BoundTypeReference.intersectedComponents(): List<BoundTypeReference> = when (this) {
            is BoundIntersectionTypeReference -> components
            is NullableTypeReference -> when (nested) {
                is BoundIntersectionTypeReference -> nested.components.map { NullableTypeReference(it) }
                else -> listOf(this)
            }
            else -> listOf(this)
        }

        private fun simplifyIsEffectivelyBottomType(components: List<BoundTypeReference>): Boolean {
            return components
                .filterNot { it.isNullable || it.baseTypeOfLowerBound.kind.allowsSubtypes }
                .twoElementPermutationsUnordered()
                .filter { (a, b) -> !a.hasSameBaseTypeAs(b) }
                .any()
        }

        /**
         * First step of simplifying a union type: remove any mentions of verbatim Any,
         * and only have nullable components iff all components are nullable.
         * @return first: new components, second: whether the result is nullable
         */
        private fun simplifyCollapseAnys(components: List<BoundTypeReference>, context: CTContext): List<BoundTypeReference>? {
            val (anys, nonAnys) = components.partition {
                val nonNullable = if (it is NullableTypeReference) it.nested else it
                nonNullable is RootResolvedTypeReference && nonNullable.baseType == context.swCtx.any
            }
            if (anys.isEmpty()) {
                return null
            }

            var newComponents = nonAnys.asSequence()

            val anyMutability = anys.asSequence()
                .map { it.mutability }
                .fold(TypeMutability.READONLY, TypeMutability::intersect)

            if (nonAnys.isEmpty()) {
                return listOf(
                    context.swCtx.any.
                        getBoundReferenceAssertNoTypeParameters(components.firstNotNullOfOrNull { it.span } ?: Span.UNKNOWN)
                        .withMutability(anyMutability)
                        .withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
                )
            }

            if (anyMutability != TypeMutability.READONLY) {
                newComponents = newComponents.map {
                    if (it.mutability == anyMutability) it else it.withMutability(it.mutability.intersect(anyMutability))
                }
            }

            return newComponents.toList()
        }

        /**
         * performs a single pass of removing components that are a supertype of any other component
         * @return whether the list was modified. If true, further calls to this method may be able to simplify
         * further.
         */
        private fun simplifyElideSupertypesSinglePass(components: MutableList<BoundTypeReference>): Boolean {
            val selfMutability = components.asSequence().map { it.mutability }.reduce(TypeMutability::intersect)

            var anySupertypesRemoved = false
            var pivotIndex = 0
            pivots@while (pivotIndex < components.size) {
                val pivotType = components[pivotIndex]
                val pivotTypeWithSelfMutability = pivotType.withMutability(selfMutability)

                var checkIndex = pivotIndex + 1
                checks@while (checkIndex < components.size) {
                    val checkType = components[checkIndex]
                    val checkTypeWithSelfMutability = checkType.withMutability(selfMutability)
                    if (checkTypeWithSelfMutability.isAssignableTo(pivotTypeWithSelfMutability)) {
                        // pivot is a supertype of checkType, so its superfluous
                        // make sure to retain the mutability of the compound type
                        if (checkType.mutability != checkTypeWithSelfMutability.mutability) {
                            components[checkIndex] = checkTypeWithSelfMutability
                        }
                        components.removeAt(pivotIndex)
                        pivotIndex = checkIndex - 1
                        anySupertypesRemoved = true
                        continue@pivots
                    } else if (pivotTypeWithSelfMutability.isAssignableTo(checkTypeWithSelfMutability)) {
                        // checkType is a supertype of pivot, so its superfluous
                        // make sure to retain the mutability of the compound type
                        if (pivotType.mutability != pivotTypeWithSelfMutability.mutability) {
                            components[pivotIndex] = pivotTypeWithSelfMutability
                        }
                        components.removeAt(checkIndex)
                        anySupertypesRemoved = true
                        continue@checks // DON'T increment checkIndex, the removal has the same effect
                    }

                    checkIndex++
                }

                pivotIndex++
            }

            return anySupertypesRemoved
        }

        private fun simplifyComponents(components: List<BoundTypeReference>, context: CTContext): List<BoundTypeReference>? {
            if (simplifyIsEffectivelyBottomType(components)) {
                // the bottom type: below every type, as no other Nothing is
                return listOf(
                    context.swCtx.getBottomType(components.firstNotNullOfOrNull { it.span } ?: Span.UNKNOWN)
                        .withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
                        .withMutability(TypeMutability.OWN)
                )
            }

            val afterStep1 = simplifyCollapseAnys(components, context)

            val newComponents = (afterStep1 ?: components).toMutableList()
            var simplifiedBySupertypeElision = false
            do {
                val simplifiedThisPass = simplifyElideSupertypesSinglePass(newComponents)
                simplifiedBySupertypeElision = simplifiedBySupertypeElision || simplifiedThisPass
            } while (simplifiedThisPass)

            if (afterStep1 == null && !simplifiedBySupertypeElision) {
                return null
            }

            return newComponents
        }
    }
}

/**
 * @return the named types this type is composed of; a type parameter bounded by an intersection (`T : A & B`)
 * contributes all of the components of its bound
 */
private fun BoundTypeReference.asRootResolvedComponents(): List<RootResolvedTypeReference> = when (this) {
    is RootResolvedTypeReference -> listOf(this)
    is NullableTypeReference -> this.nested.asRootResolvedComponents()
    is BoundTypeArgument -> this.type.asRootResolvedComponents()
    is GenericTypeReference -> this.effectiveBound.asRootResolvedComponents()
    is ErroneousType -> emptyList()
    is TypeVariable -> error("cannot validate during type inference")
    is BoundIntersectionTypeReference -> this.components.flatMap { it.asRootResolvedComponents() }
    // a value of a union is of just one of the components, so the parameterizations of the others don't apply to it
    is BoundUnionTypeReference -> emptyList()
}

private class IrIntersectionTypeImpl(
    override val components: List<IrType>,
    override val isNullable: Boolean,
    override val mutability: IrTypeMutability,
) : IrIntersectionType {
    override fun asNullable(): IrType {
        if (isNullable) {
            return this
        }
        return IrIntersectionTypeImpl(
            components.map { it.asNullable() },
            true,
            mutability,
        )
    }
}