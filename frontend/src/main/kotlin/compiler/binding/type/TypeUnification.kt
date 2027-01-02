package compiler.binding.type

import compiler.InternalCompilerError
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.SlotOwnership
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import compiler.diagnostic.*
import compiler.lexer.Span

/* TODO: optimization potential
 * Have a custom collection class that optimizes the get-a-copy-plus-one-element use-case
 * Set-properties are probably not needed because we can track changes there explicitly
 * and answer the question "Did this unification produce any errors?" without the set-contains
 * operation done now
 */
class TypeUnification private constructor(
    private val variableStates: Map<BoundTypeParameter, TypeUnification.VariableState>,
    val diagnostics: Set<Diagnostic>,
) {
    /** what of this unification steers unify: the states of the variables, not the diagnostics */
    internal val stateOfVariables: Any get() = variableStates

    fun getErrorsNotIn(previous: TypeUnification): Sequence<Diagnostic> {
        return diagnostics.asSequence()
            .filter { it.severity >= Diagnostic.Severity.ERROR }
            .filter { it !in previous.diagnostics }
    }

    fun plusDiagnostic(diagnostic: Diagnostic): TypeUnification {
        return TypeUnification(variableStates, this.diagnostics + diagnostic)
    }

    internal fun diagnosticForReporting(diagnostic: Diagnostic): Diagnostic {
        if (diagnostic::class != ValueNotAssignableDiagnostic::class) {
            return diagnostic
        }
        return (diagnostic as ValueNotAssignableDiagnostic).withTypeRenderingContext(this)
    }

    internal fun diagnosticsForReporting(): Set<Diagnostic> {
        return diagnostics.map { diagnosticForReporting(it) }.toSet()
    }

    /** Renders settled type variables with their final inference views, or the raw type if any variable is unresolved. */
    internal fun renderTypeForDiagnostic(type: BoundTypeReference): String {
        val context = TypeUnification(
            variableStates.mapNotNull { (parameter, state) ->
                if (!isBoundToExactlyOneType(parameter)) {
                    null
                } else {
                    parameter to state.copy(isErroneous = false)
                }
            }.toMap(),
            diagnostics,
        )
        if (type.hasUnresolvedVariablesForRendering(context)) {
            return type.toString()
        }
        return try {
            type.instantiateFreeVariables(context).toString()
        } catch (_: TypeVariableNotUnderInferenceException) {
            type.toString()
        } catch (_: InternalCompilerError) {
            type.toString()
        }
    }

    private fun BoundTypeReference.hasUnresolvedVariablesForRendering(
        context: TypeUnification,
        visiting: MutableSet<BoundTypeParameter> = mutableSetOf(),
    ): Boolean = when (this) {
        is TypeVariable -> hasUnresolvedBindingForRendering(parameter, context, visiting) ||
            asGeneric.mutabilityParameter?.hasUnresolvedVariablesForRendering(context, visiting) == true
        is RootResolvedTypeReference ->
            mutabilityParameter?.hasUnresolvedVariablesForRendering(context, visiting) == true ||
                arguments.orEmpty().any { it.hasUnresolvedVariablesForRendering(context, visiting) }
        is BoundTypeArgument -> type.hasUnresolvedVariablesForRendering(context, visiting)
        is NullableTypeReference -> nested.hasUnresolvedVariablesForRendering(context, visiting)
        is BoundIntersectionTypeReference -> components.any { it.hasUnresolvedVariablesForRendering(context, visiting) }
        is BoundUnionTypeReference -> components.any { it.hasUnresolvedVariablesForRendering(context, visiting) }
        is GenericTypeReference -> mutabilityParameter?.hasUnresolvedVariablesForRendering(context, visiting) == true
        else -> false
    }

    private fun hasUnresolvedBindingForRendering(
        parameter: BoundTypeParameter,
        context: TypeUnification,
        visiting: MutableSet<BoundTypeParameter>,
    ): Boolean {
        val state = context.variableStates[parameter] ?: return true
        if (!visiting.add(parameter)) {
            return true
        }
        try {
            return listOf(state.lowerBound, state.upperBound)
                .any { it.hasUnresolvedVariablesForRendering(context, visiting) }
        } finally {
            visiting.remove(parameter)
        }
    }

    /**
     * @return `this`, plus the constraint that `value(parameter).isAssignableTo(upperBound)`.
     */
    fun plusSubtypeConstraint(
        parameter: BoundTypeParameter,
        upperBound: BoundTypeReference,
        assignmentLocation: Span
    ): TypeUnification {
        val stateBefore = variableStates[parameter] ?: throw TypeVariableNotUnderInferenceException(parameter)
        if (stateBefore.isExact) {
            return upperBound.unify(stateBefore.upperBound, assignmentLocation, this)
        }

        val newUpperBound = stateBefore.upperBound.intersect(upperBound)
        if (newUpperBound.isNonNullableNothing) {
            // incompatible constraints. The question is: is the incompatibility from other constraints, or the default upper bound?
            val unificationWithDefaultBound = stateBefore.staticUpperBound
                .takeUnless { it.mentionsTypeVariables }
                ?.unify(upperBound, assignmentLocation, this)
                ?: this
            return if (unificationWithDefaultBound.getErrorsNotIn(this).any()) {
                unificationWithDefaultBound
            } else {
                this.plusDiagnostic(UnsatisfiableTypeVariableConstraintsDiagnostic.forSubtypeConstraint(parameter, stateBefore, upperBound, assignmentLocation))
            }
        }

        val unificationWithLowerBound = newUpperBound.unify(stateBefore.lowerBound, assignmentLocation, this)
        if (unificationWithLowerBound.getErrorsNotIn(this).any()) {
            return this.plusDiagnostic(UnsatisfiableTypeVariableConstraintsDiagnostic.forSubtypeConstraint(parameter, stateBefore, upperBound, assignmentLocation))
        }

        return TypeUnification(
            unificationWithLowerBound.variableStates + mapOf(parameter to stateBefore.copy(upperBound = newUpperBound)),
            diagnostics,
        )
    }

    /**
     * @return `this`, plus the constraint that `lowerBound.isAssignableTo(value(parameter))`.
     */
    fun plusSupertypeConstraint(
        parameter: BoundTypeParameter,
        lowerBound: BoundTypeReference,
        assignmentLocation: Span
    ): TypeUnification {
        val stateBefore = variableStates[parameter] ?: throw TypeVariableNotUnderInferenceException(parameter)
        if (stateBefore.isExact) {
            return stateBefore.lowerBound.unify(lowerBound, assignmentLocation, this)
        }
        val newLowerBound = stateBefore.lowerBound.closestCommonSupertypeWith(lowerBound)
        val unificationWithUpperBound = stateBefore.upperBound.unify(newLowerBound, assignmentLocation, this)
        if (unificationWithUpperBound.getErrorsNotIn(this).any()) {
            // incompatible constraints. The question is: is the incompatibility from other constraints, or the default upper bound?
            val unificationWithDefaultBound = stateBefore.staticUpperBound
                .takeUnless { it.mentionsTypeVariables }
                ?.unify(lowerBound, assignmentLocation, this)
                ?: this
            if (unificationWithDefaultBound.getErrorsNotIn(this).any()) {
                return unificationWithDefaultBound
            }

            return this.plusDiagnostic(UnsatisfiableTypeVariableConstraintsDiagnostic.forSupertypeConstraint(parameter, stateBefore, lowerBound, assignmentLocation))
        }

        val unificationWithStaticBound = unificationWithUpperBound.plusStaticCheck(parameter, stateBefore, newLowerBound, assignmentLocation)
        if (unificationWithStaticBound.getErrorsNotIn(this).any()) {
            // again: is the incompatibility from other constraints, or the bound?
            val unificationOfConstraintAlone = this.plusStaticCheck(parameter, stateBefore, lowerBound, assignmentLocation)
            if (unificationOfConstraintAlone.getErrorsNotIn(this).any()) {
                return unificationOfConstraintAlone
            }

            return this.plusDiagnostic(UnsatisfiableTypeVariableConstraintsDiagnostic.forSupertypeConstraint(parameter, stateBefore, lowerBound, assignmentLocation))
        }

        return TypeUnification(
            unificationWithStaticBound.variableStates + mapOf(parameter to stateBefore.copy(lowerBound = newLowerBound)),
            diagnostics,
        )
    }

    /**
     * Checks [candidate] against the [VariableState.staticUpperBound] of [parameter], with [candidate] substituted for
     * [parameter]. Because this goes through unification, it also constrains the other variables mentioned in the bound:
     * for `_N : Nested & _M`, the mutability of [candidate] is left over for `_M`.
     * A no-op if the static bound mentions no type variables: [VariableState.upperBound] started out as that bound and
     * has only been narrowed since, and callers check [candidate] against [VariableState.upperBound] already.
     */
    private fun plusStaticCheck(
        parameter: BoundTypeParameter,
        state: VariableState,
        candidate: BoundTypeReference,
        assignmentLocation: Span,
    ): TypeUnification {
        if (!state.staticUpperBound.mentionsTypeVariables) {
            return this
        }

        val withCandidate = forSubstitution(listOf(parameter), listOf(invariantArgument(candidate)))
        return state.staticUpperBound.instantiateAllParameters(withCandidate).unify(candidate, assignmentLocation, this)
    }

    /**
     * @return `this`, plus the constraint that [parameter] should be bound to exactly [binding]. Use for explicit type
     * arguments only.
     */
    fun plusExactBinding(
        parameter: BoundTypeParameter,
        binding: BoundTypeArgument,
        assignmentLocation: Span
    ): TypeUnification {
        val stateBefore = variableStates[parameter] ?: throw TypeVariableNotUnderInferenceException(parameter)
        val unificationWithUpperBound = stateBefore.upperBound.unify(binding.type, assignmentLocation, this)
        val errorWithUpperBound = unificationWithUpperBound.getErrorsNotIn(this).filterIsInstance<ValueNotAssignableDiagnostic>().firstOrNull()
        if (errorWithUpperBound != null) {
            return this.plusDiagnostic(TypeArgumentOutOfBoundsDiagnostic(parameter.astNode, binding, errorWithUpperBound.reason))
        }
        unificationWithUpperBound.getErrorsNotIn(this).filterIsInstance<CyclicSubtypeCheckDiagnostic>().firstOrNull()?.let {
            return this.plusDiagnostic(it)
        }

        val unificationWithLowerBound = binding.unify(stateBefore.lowerBound, assignmentLocation, this)
        if (unificationWithLowerBound.getErrorsNotIn(this).any()) {
            return unificationWithLowerBound
        }

        // a binding with a variance is the captured type argument of a receiver, within the bounds already
        val unificationWithStaticBound = if (binding.variance == TypeVariance.UNSPECIFIED) {
            unificationWithLowerBound.plusStaticCheck(parameter, stateBefore, binding.type, assignmentLocation)
        } else {
            unificationWithLowerBound
        }
        val errorWithStaticBound = unificationWithStaticBound.getErrorsNotIn(this).filterIsInstance<ValueNotAssignableDiagnostic>().firstOrNull()
        if (errorWithStaticBound != null) {
            return this.plusDiagnostic(TypeArgumentOutOfBoundsDiagnostic(parameter.astNode, binding, errorWithStaticBound.reason))
        }
        if (unificationWithStaticBound.getErrorsNotIn(this).any()) {
            return unificationWithStaticBound
        }

        return TypeUnification(
            unificationWithStaticBound.variableStates + mapOf(parameter to stateBefore.copy(upperBound = binding, lowerBound = binding, isExact = true)),
            diagnostics,
        )
    }

    fun mergedWith(other: TypeUnification, dupeHandler: (BoundTypeParameter, VariableState, VariableState, Diagnosis) -> VariableState): TypeUnification {
        val diagnosis = CollectingDiagnosis()
        val resultStates = this.variableStates.toMutableMap()
        for ((param, otherState) in other.variableStates) {
            resultStates.merge(param, otherState) { selfState, _ ->
                if (selfState == otherState) {
                    selfState
                } else {
                    dupeHandler(param, selfState, otherState, diagnosis)
                }
            }
        }
        return TypeUnification(
            resultStates,
            buildSet {
                addAll(this@TypeUnification.diagnostics)
                addAll(other.diagnostics)
                addAll(diagnosis.findings)
            },
        )
    }

    /**
     * Binds [parameter] exactly to [binding], if [parameter] may be captured and isn't bound exactly already. A capture of
     * a type argument with a variance stands for all the types the type argument does: `out A` for `A` and its subtypes.
     * @return `null` if [parameter] cannot be captured
     */
    fun plusCapture(
        parameter: BoundTypeParameter,
        binding: BoundTypeArgument,
        assignmentLocation: Span,
    ): TypeUnification? {
        val state = variableStates[parameter] ?: return null
        if (!state.isCapturable || state.isExact) {
            return null
        }

        return plusExactBinding(parameter, binding, assignmentLocation)
    }

    /**
     * @return whether [parameter] is bound by this [TypeUnification], or under inference in it
     */
    fun binds(parameter: BoundTypeParameter): Boolean = parameter in variableStates

    /**
     * @return whether [parameter] can only stand for a single type, regardless of any further constraints
     */
    fun isBoundToExactlyOneType(parameter: BoundTypeParameter): Boolean {
        val state = variableStates[parameter] ?: return false
        return state.isExact || state.lowerBound == state.upperBound
    }

    /**
     * @return `this`, with [parameters] taking an [ErroneousType] as their final value: a constraint on them failed
     * and was reported, so whatever else they would be inferred to, e.g. their bound, would only lead to more
     * errors about the same mistake
     */
    fun plusErroneous(parameters: Collection<BoundTypeParameter>): TypeUnification {
        if (parameters.none { it in variableStates }) {
            return this
        }
        return TypeUnification(
            variableStates.mapValues { (parameter, state) -> if (parameter in parameters) state.copy(isErroneous = true) else state },
            diagnostics,
        )
    }

    fun getFinalValueFor(parameter: BoundTypeParameter): BoundTypeReference {
        val state = variableStates[parameter] ?: return instantiateUnbound(parameter)
        if (state.isErroneous) {
            return ErroneousType(parameter.context, NamedTypeReference(parameter.astNode.name), null, emptyList())
        }
        if (state.isSubstitution) {
            return state.lowerBound
        }

        val raw = state.lowerBound.takeUnless { it.isNonNullableNothing }
            ?.let { lowerBound -> if (state.lowerBoundIsOnlyOwnValues) lowerBound.withMutability(state.mutabilityForOwnValues) else lowerBound }
            ?: when {
                !state.staticUpperBound.mentionsTypeVariables -> state.upperBound
                // not inferable, see plusFinalValueChecks
                state.staticUpperBound.mentionsTypeVariable(parameter) -> state.upperBound
                else -> state.upperBound.intersect(state.staticUpperBound.instantiateFreeVariables(this).asReadType())
            }

        return raw.instantiateFreeVariables(this)
    }

    /**
     * What the type that the result of a call is expected to have tells about the type arguments of that call. E.g. for
     * `x: Box<String> = Box()`, that `T` is `String`. As a type parameter is never bound to an `own` type (see
     * [VariableState.lowerBoundIsOnlyOwnValues]), it also tells the mutability to pick instead: `b: Box<const Foo> = Box(Foo())`.
     * @param returnType the return type of the function being called, with the [TypeVariable]s of this unification
     * @return `this`, plus the constraint that [returnType] is assignable to [expectedType]; except for the parts of that
     * constraint that cannot be met. These are for the code using the return value to complain about.
     */
    fun plusExpectedType(
        returnType: BoundTypeReference,
        expectedType: BoundTypeReference,
        assignmentLocation: Span,
    ): TypeUnification {
        if (!returnType.mentionsTypeVariables) {
            return this
        }

        val withExpectedType = expectedType.unify(returnType, assignmentLocation, this)
        if (withExpectedType.getErrorsNotIn(this).any()) {
            return this
        }
        if (withExpectedType.variableStates.values.any { it.needsOwnValue }) {
            // the expected type asks for an `own` value, which a type parameter cannot give
            return this
        }

        val hasOwnValues = variableStates.values.any { it.lowerBoundIsOnlyOwnValues }
        val unjustifiedlyNarrowed = withExpectedType.variableStates.filter { (parameter, state) ->
            val stateBefore = variableStates.getValue(parameter)
            if (state.isExact || !state.lowerBound.isNonNullableNothing || state.upperBound == stateBefore.upperBound) {
                return@filter false
            }
            if (parameter.isMutabilityParameter) {
                // e.g. ties a decorator to the mutability of the value it decorates. Only `own` values can take any mutability
                return@filter !hasOwnValues
            }
            // a lower bound is checked against the static bound when it is added
            plusStaticCheck(parameter, stateBefore, state.upperBound, assignmentLocation).getErrorsNotIn(this).any()
        }
        if (unjustifiedlyNarrowed.isEmpty()) {
            return withExpectedType
        }

        return TypeUnification(
            withExpectedType.variableStates + unjustifiedlyNarrowed.mapValues { (parameter, _) -> variableStates.getValue(parameter) },
            withExpectedType.diagnostics,
        )
    }

    /**
     * The bound of [parameter], instantiated; [parameter] itself in it (`T : Comparable<T>`) is the top type.
     */
    private fun instantiateUnbound(parameter: BoundTypeParameter): BoundTypeReference {
        if (!parameter.bound.mentionsTypeParameter(parameter)) {
            return parameter.bound.instantiateAllParameters(this)
        }

        val top = invariantArgument(parameter.context.swCtx.getTopType(parameter.astNode.span))
        val selfAsTop = TypeUnification(variableStates + mapOf(parameter to VariableState(top, top, top, true)), diagnostics)
        return parameter.bound.instantiateAllParameters(selfAsTop)
    }

    /**
     * `this`, plus an error for each variable that inference can't pick a value for: one without a lower bound, whose
     * static upper bound mentions it (`T : Comparable<T>`); and one that only an `own` type fits
     * ([VariableState.needsOwnValue]).
     */
    fun plusFinalValueChecks(inferenceLocation: Span): TypeUnification {
        if (diagnostics.any { it.severity >= Diagnostic.Severity.ERROR }) {
            return this
        }

        val notInferable = variableStates.entries.filter { (parameter, state) ->
            !state.isExact
                && state.lowerBound.isNonNullableNothing
                && state.staticUpperBound.mentionsTypeVariable(parameter)
        }

        val withNotInferable = notInferable.fold(this) { carry, (parameter, _) ->
            carry.plusDiagnostic(TypeVariableNotInferableDiagnostic(parameter.astNode, inferenceLocation))
        }

        return variableStates.entries
            .filter { (_, state) -> state.needsOwnValue }
            .fold(withNotInferable) { carry, (parameter, _) ->
                carry.plusDiagnostic(TypeVariableNeedsOwnTypeDiagnostic(parameter.astNode, inferenceLocation))
            }
    }

    /**
     * [getFinalValueFor], where a parameter bound to an invariant type argument is that type
     */
    fun getFinalTypeFor(parameter: BoundTypeParameter): BoundTypeReference {
        val value = getFinalValueFor(parameter)
        // a ref one stays a type argument: what the parameter is instantiated with takes the ownership, see BoundTypeArgument.instantiateWith
        return if (value is BoundTypeArgument && value.variance == TypeVariance.UNSPECIFIED && value.ownership == SlotOwnership.OWNED) value.type else value
    }

    val bindings: Iterable<Pair<BoundTypeParameter, BoundTypeReference>> = object : Iterable<Pair<BoundTypeParameter, BoundTypeReference>> {
        override fun iterator(): Iterator<Pair<BoundTypeParameter, BoundTypeReference>> {
            return variableStates.keys
                .map { param -> param to getFinalValueFor(param) }
                .iterator()
        }
    }

    override fun toString(): String {
        val bindingsStr = variableStates.entries.asSequence()
            .flatMap { (param, state) ->
                if (state.isExact || state.lowerBound == state.upperBound) return@flatMap sequenceOf("${param.name} = ${state.lowerBound}")
                sequenceOf("${param.name} : ${state.upperBound}") + (
                    sequenceOf(state.lowerBound)
                        .filterNot { it.isNonNullableNothing }
                        .map { "$it : ${param.name}" }
                )
            }
            .joinToString(
                prefix = "[",
                separator = ", ",
                postfix = "]",
            )
        val nErrors = diagnostics.count { it.severity >= Diagnostic.Severity.ERROR }

        return "$bindingsStr Errors:$nErrors"
    }

    companion object {
        val EMPTY = TypeUnification(emptyMap(), emptySet())

        private fun invariantArgument(type: BoundTypeReference) = BoundTypeArgument(
            type.context,
            AstSpecificTypeArgument(TypeVariance.UNSPECIFIED, type.asAstReference()),
            TypeVariance.UNSPECIFIED,
            type,
        )

        /**
         * @param capturableParameters see [plusCapture]
         */
        fun forInferenceOf(
            parameters: Collection<BoundTypeParameter>,
            capturableParameters: Collection<BoundTypeParameter> = emptySet(),
        ): TypeUnification {
            return TypeUnification(
                parameters.associateWith {
                    val staticUpperBound = it.bound.withTypeVariables(parameters)
                    val upperBound = staticUpperBound.takeUnless { bound -> bound.mentionsTypeVariables }
                        ?: it.context.swCtx.getTopType(it.astNode.span)
                    VariableState(staticUpperBound, upperBound, it.context.swCtx.getBottomType(it.astNode.span), false, it in capturableParameters)
                },
                emptySet(),
            )
        }

        /**
         * Binds each of [parameters] to its argument as is. Unlike [fromExplicit] it doesn't check the arguments against
         * the bounds, which validating the type reference does, so it works with [TypeVariable]s of another inference.
         */
        fun forSubstitution(parameters: List<BoundTypeParameter>, arguments: List<BoundTypeArgument>): TypeUnification {
            return TypeUnification(
                parameters.zip(arguments).associate { (parameter, argument) ->
                    parameter to VariableState(argument, argument, argument, true, isSubstitution = true)
                },
                emptySet(),
            )
        }

        /**
         * For a type reference or function call, builds a [TypeUnification] that contains the explicit type arguments. E.g.:
         *
         *     class X<E, T> {}
         *
         *     val foo: X<Int, Boolean>
         *
         * Then you would call `fromExplicit(<params of base type X>, listOf(<int type arg, boolean type arg>), ...)`
         * and the return value would be `[E = Int, T = Boolean] Errors: 0`
         *
         * @param allTypeParameters all type parameters in play for the inference, see [compiler.binding.BoundFunction.allTypeParameters]
         * @param declaredTypeParameters the type parameters declared at the specific inference location, see [compiler.binding.BoundFunction.declaredTypeParameters]
         * @param argumentsLocation Location of where the type arguments are being supplied. Used as a fallback
         * for [Diagnostic]s if there are no type arguments and [allowZeroTypeArguments] is false
         * @param allowMissingTypeArguments Whether 0 type arguments is valid even if [declaredTypeParameters] is non-empty.
         * This is the case for function invocations, but type references always need to specify all type args.
         * @param capturableParameters see [plusCapture]
         */
        fun fromExplicit(
            allTypeParameters: Collection<BoundTypeParameter>,
            declaredTypeParameters: List<BoundTypeParameter>,
            arguments: List<BoundTypeArgument>?,
            argumentsLocation: Span,
            allowMissingTypeArguments: Boolean = false,
            capturableParameters: Collection<BoundTypeParameter> = emptySet(),
        ): TypeUnification {
            var unification = forInferenceOf(allTypeParameters, capturableParameters)

            if (arguments == null) {
                if (declaredTypeParameters.isNotEmpty() && !allowMissingTypeArguments) {
                    for (typeParam in declaredTypeParameters) {
                        unification = unification.plusDiagnostic(MissingTypeArgumentDiagnostic(typeParam.astNode, argumentsLocation))
                    }
                }

                return unification
            }

            for (i in 0..declaredTypeParameters.lastIndex.coerceAtMost(arguments.lastIndex)) {
                val parameter = declaredTypeParameters[i]
                val argument = arguments[i]
                unification = unification.plusExactBinding(parameter, argument, argument.span ?: Span.UNKNOWN)
            }

            for (i in arguments.size..declaredTypeParameters.lastIndex) {
                unification = unification.plusDiagnostic(
                    MissingTypeArgumentDiagnostic(
                        declaredTypeParameters[i].astNode,
                        arguments.lastOrNull()?.span ?: argumentsLocation,
                    )
                )
            }
            if (arguments.size > declaredTypeParameters.size) {
                unification = unification.plusDiagnostic(
                    SuperfluousTypeArgumentsDiagnostic(
                        declaredTypeParameters.size,
                        arguments[declaredTypeParameters.size].astNode,
                    )
                )
            }

            return unification
        }
    }

    data class VariableState(
        val staticUpperBound: BoundTypeReference,
        val upperBound: BoundTypeReference,
        /**
         * TODO: this can become a union type as soon as that is implemented, and the ::closestCommonSupertype approximation can be yeeted
         */
        val lowerBound: BoundTypeReference,
        val isExact: Boolean,
        val isCapturable: Boolean = false,
        /** see [plusErroneous] */
        val isErroneous: Boolean = false,
        /**
         * Whether the variable is replaced with exactly the type it is bound to, see [forSubstitution]. [TypeVariable]s in
         * that type belong to another inference, even where they are for the same type parameters: when
         * inferring the `T` for a call to the constructor of `class Foo<T> : Bar<T>`, `T` is substituted with the
         * variable for `T` to get to the `Bar<T>`.
         */
        val isSubstitution: Boolean = false,
    ) {
        /**
         * Whether only `own` values were given for this variable. `own` is a promise about a single reference,
         * and generic code makes any number of references to a value of a type parameter, so the variable isn't bound to
         * the `own` type; it takes the [mutabilityForOwnValues] instead. `Nothing` is `own`, too, but
         * has no values that could be referenced twice.
         */
        val lowerBoundIsOnlyOwnValues: Boolean get() = !isExact
            && lowerBound.mutability == TypeMutability.OWN
            && !lowerBound.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE).isNonNullableNothing

        /**
         * An `own` value fits any mutability; this picks the one the other constraints ask for, and `mut` if they
         * don't ask for any.
         */
        val mutabilityForOwnValues: TypeMutability get() = when (val ofUpperBound = upperBound.mutability) {
            TypeMutability.MUTABLE,
            TypeMutability.IMMUTABLE -> ofUpperBound
            TypeMutability.READONLY -> TypeMutability.MUTABLE
            // see needsOwnValue
            TypeMutability.OWN -> TypeMutability.MUTABLE
        }

        /**
         * Whether only an `own` type fits this variable: there are only `own` values for it, and the other constraints
         * ask for both `mut` and `const` (`fn f<T : mut Foo>(x: T, c: Consumer<in T>)` called with a
         * `Consumer<in const Foo>`). There is no type to bind the variable to, then.
         */
        val needsOwnValue: Boolean get() = lowerBoundIsOnlyOwnValues && upperBound.mutability == TypeMutability.OWN
    }
}

class TypeVariableNotUnderInferenceException(val parameter: BoundTypeParameter) : RuntimeException("Cannot work with type variable ${parameter.name} because of missing inference context")