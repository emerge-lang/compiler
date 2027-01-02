package compiler.binding.expression

import compiler.ast.AstAnnotationSet
import compiler.ast.VariableDeclaration
import compiler.ast.VariableOwnership
import compiler.ast.expression.InvocationExpression
import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.*
import compiler.binding.basetype.BoundClassConstructor
import compiler.binding.basetype.InheritedBoundMemberFunction
import compiler.binding.basetype.computeTypeArgumentsByRootFunction
import compiler.binding.context.*
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.expression.BoundExpression.ImplyingResult
import compiler.binding.expression.BoundInvocationExpression.CandidateFilter.Result
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.*
import compiler.binding.type.*
import compiler.diagnostic.*
import compiler.handleCyclicInvocation
import compiler.lexer.IdentifierToken
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import compiler.util.mapToBackendIrWithDebugLocations
import io.github.tmarsteel.emerge.backend.api.ir.*
import io.github.tmarsteel.emerge.common.EmergeConstants

class BoundInvocationExpression(
    /** the context after all [valueArguments] have been evaluated */
    override val context: ExecutionScopedCTContext,
    /** the context before any of the [valueArguments] is evaluated */
    private val contextBeforeInvocation: ExecutionScopedCTContext,
    override val declaration: InvocationExpression,
    /** The receiver expression; is null if not specified in the source */
    receiverExpression: BoundExpression<*>?,
    /** non-null iff the function is invoked with the null-safe operator `?.`; implies [receiverExpression] != null */
    val nullSafeAccess: NullSafeAccess?,
    val functionNameToken: IdentifierToken,
    valueArguments: List<BoundExpression<*>>,
    val candidateFilter: CandidateFilter?,
    val disambiguationBehavior: DisambiguationBehavior,
    /**
     * if true, the receiver and arguments are owned by another expression, which marks them used and applies
     * [receiverUsage] and [argumentUsages] where it sees fit
     */
    private val operandUsagesAppliedByCaller: Boolean = false,
    private val preferredFunction: PreferredFunction? = null,
    private val dispatchOnNonNullReceiver: Boolean = false,
    private val receiverAlreadyAnalysed: Boolean = false,
) : BoundExpression<InvocationExpression>, BoundExecutable<InvocationExpression> {

    var receiverExpression = receiverExpression
        private set
    var valueArguments = valueArguments
        private set

    private val seanHelper = SeanHelper()

    /**
     * The result of the function dispatching. Is meaningful after [semanticAnalysisPhase2]; remains null after
     * phase 2 if the invoked function could not be resolved
     */
    val functionToInvoke: BoundFunction? get() = chosenOverload?.candidate
    private var chosenOverload: OverloadCandidateEvaluation? = null

    /** null if no overload was selected, false if an invalid one was selected only to report its diagnostics */
    internal val chosenOverloadIsLegal: Boolean? get() = chosenOverload?.isLegalCandidate
    internal val chosenOverloadHasMismatchingReceiverBaseType: Boolean
        get() = chosenOverload?.indicesOfParametersWithMismatchingBaseType?.contains(0) == true
    internal val chosenOverloadReceiverMentionsTypeVariables: Boolean
        get() {
            val candidate = chosenOverload?.candidate ?: return false
            val receiverType = candidate.parameterTypes.firstOrNull() ?: return false
            return receiverType.withTypeVariables(candidate.allTypeParameters).mentionsTypeVariables
        }

    /** whether [functionToInvoke] has the name given by the [PreferredFunction] */
    var isPreferredFunctionChosen: Boolean by seanHelper.resultOfPhase2() // reassigned if phase 2 is re-entered by cyclic type inference
        private set

    /**
     * Whether the function declares to return an `own` value: nothing else refers to it, so changing it has no effect
     * on anything else. What a function with a return type like `^m T` gives back is not fresh, even if `^m` turns out to be `own`.
     */
    val returnsFreshObject: Boolean get() = functionToInvoke?.returnType?.mutability == TypeMutability.OWN

    /** the type of the value returned by [functionToInvoke] */
    private val returnTypeOfInvokedFunction: BoundTypeReference? get() = chosenOverload?.returnType ?: chosenOverload?.candidate?.returnType

    override val type: BoundTypeReference? get() {
        val returnType = returnTypeOfInvokedFunction?.let { if (demotesOwnResult) it.withMutability(TypeMutability.MUTABLE) else it } ?: return null
        return if (skipsInvocationOnNullReceiver) returnType.withCombinedNullability(TypeReference.Nullability.NULLABLE) else returnType
    }

    /**
     * Whether the invocation is skipped (and this expression evaluates to `null`) if the receiver evaluates to `null`.
     * True iff the invocation uses `?.` on a receiver of a nullable type.
     */
    private val skipsInvocationOnNullReceiver: Boolean
        get() = nullSafeAccess != null && receiverExceptReferringType?.type?.isNullable == true

    /**
     * The type of the receiver to consider for selecting the function to invoke. With `?.`, the invocation only
     * happens with a non-null receiver.
     */
    private val receiverTypeForDispatch: BoundTypeReference? get() {
        val receiverType = receiverExpression?.type ?: return null
        return if (nullSafeAccess != null || dispatchOnNonNullReceiver) {
            receiverType.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
        } else {
            receiverType
        }
    }

    override val implications: List<BoundExpression.ResultImplication> get() {
        if (skipsInvocationOnNullReceiver) {
            // the result may also come from the receiver being null, the implications below don't hold
            return emptyList()
        }
        val fn = functionToInvoke ?: return emptyList()
        val arguments = listOfNotNull(receiverExpression) + valueArguments
        return when (fn.canonicalName) {
            // isNull(x) is true iff x evaluates to null
            EmergeConstants.CoreModule.IS_NULL_FN_NAME -> mapImplications(
                arguments.singleOrNull() ?: return emptyList(),
                ImplyingResult.NULL_VALUE to ImplyingResult.BOOL_TRUE,
                ImplyingResult.NON_NULL_VALUE to ImplyingResult.BOOL_FALSE,
            )
            EmergeConstants.CoreModule.BOOL_BITWISE_NOT_FN_NAME -> mapImplications(
                arguments.singleOrNull() ?: return emptyList(),
                ImplyingResult.BOOL_TRUE to ImplyingResult.BOOL_FALSE,
                ImplyingResult.BOOL_FALSE to ImplyingResult.BOOL_TRUE,
            )
            // `&` and `|` on Bool: both operands are evaluated (no short-circuiting): if `a & b` is true, both are true
            EmergeConstants.CoreModule.BOOL_BITWISE_AND_FN_NAME -> arguments.flatMap { mapImplications(it, ImplyingResult.BOOL_TRUE to ImplyingResult.BOOL_TRUE) }
            EmergeConstants.CoreModule.BOOL_BITWISE_OR_FN_NAME -> arguments.flatMap { mapImplications(it, ImplyingResult.BOOL_FALSE to ImplyingResult.BOOL_FALSE) }
            else -> emptyList()
        }
    }

    /**
     * @param mapping for each result of [argument]: the result of this invocation that it is implied by
     * @return the implications of [argument], for the results of this invocation
     */
    private fun mapImplications(argument: BoundExpression<*>, vararg mapping: Pair<ImplyingResult, ImplyingResult>): List<BoundExpression.ResultImplication> {
        return argument.implications.mapNotNull { implication ->
            val onResult = mapping.firstOrNull { it.first == implication.onResult }?.second ?: return@mapNotNull null
            BoundExpression.ResultImplication(onResult, implication.typeRefinements)
        }
    }

    var typeArguments: List<BoundTypeArgument>? = null
        private set

    /**
     * [receiverExpression], but `null` iff it is a direct referral to a [BoundBaseTypeDefinition]
     */
    private val receiverExceptReferringType: BoundExpression<*>?
        get() = receiverExpression?.takeUnless {
            it is BoundIdentifierExpression && (it.referral as? BoundIdentifierExpression.ReferringType)?.let { referral -> referral.atom == null } == true
        }

    /** the context right after the invoked function returned; for [nullSafeAccess], only reached if the receiver is not null */
    private val contextAfterInvocation = MutableExecutionScopedCTContext.deriveFrom(context)

    /** for [nullSafeAccess]: where the receiver evaluated to null, so the arguments are not evaluated and the function is not invoked */
    private val contextWhenReceiverNull = nullSafeAccess?.let { MutableExecutionScopedCTContext.deriveFrom(receiverExpression!!.modifiedContext) }

    override val modifiedContext: ExecutionScopedCTContext = MutableExecutionScopedCTContext.deriveFrom(
        InvocationJoinExecutionScopedCTContext(
            contextBeforeInvocation,
            if (nullSafeAccess == null) contextAfterInvocation else SingleBranchJoinExecutionScopedCTContext(
                receiverExpression!!.modifiedContext,
                contextAfterInvocation,
                contextWhenReceiverNull!!,
            ),
        )
    )

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) =
        seanHelper.phase1(diagnosis) {
            if (!receiverAlreadyAnalysed) {
                receiverExpression?.semanticAnalysisPhase1(diagnosis)
                (receiverExpression as? BoundIdentifierExpression)?.allowTypeReferral()
                receiverExpression?.markEvaluationResultUsed()
            }
            valueArguments.forEach { it.semanticAnalysisPhase1(diagnosis) }
            typeArguments = declaration.typeArguments?.map { context.resolveTypeArgument(it) }
            typeArguments?.forEach {
                if (it.astNode is AstWildcardTypeArgument) {
                    diagnosis.wildcardTypeArgumentOnInvocation(it)
                } else if (it.variance != TypeVariance.UNSPECIFIED) {
                    diagnosis.varianceOnInvocationTypeArgument(it)
                }
            }
        }

    private var evaluationResultUsed = false
    override fun markEvaluationResultUsed() {
        seanHelper.requirePhase1Done()
        seanHelper.requirePhase2NotDone()
        evaluationResultUsed = true
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            isPreferredFunctionChosen = false

            if (!operandUsagesAppliedByCaller) {
                valueArguments.forEach { it.markEvaluationResultUsed() }
            }

            val receiver = receiverExpression
            if (!receiverAlreadyAnalysed) {
                receiver?.semanticAnalysisPhase2(diagnosis)
                if (nullSafeAccess != null) {
                    if (receiver!!.type?.isNullable == false) {
                        diagnosis.superfluousSafeObjectTraversal(receiver, nullSafeAccess.accessOperatorToken)
                    }
                    val receiverImplications = receiver.implications
                    VariableTypeRefinement.trackImplications(receiverImplications, ImplyingResult.NON_NULL_VALUE, nullSafeAccess.contextWhenReceiverNotNull)
                    VariableTypeRefinement.trackImplications(receiverImplications, ImplyingResult.NULL_VALUE, contextWhenReceiverNull!!)
                }
            }

            val availableOverloads: AvailableOverloads? = if (receiver == null || (receiver.type != null && receiver.type !is ErroneousType)) {
                collectOverloadCandidates(functionNameToken.value)
            } else {
                // receiver is present but type is not known -> cannot determine overload
                null
            }

            val preferredOverloads: AvailableOverloads? = preferredFunction
                ?.takeIf { availableOverloads != null && it.isApplicable() }
                ?.let { collectOverloadCandidates(it.name) }
            val preferredOperators = preferredOverloads?.candidates
                ?.flatMap { it.overloads }
                ?.filter { it.attributes.isDeclaredOperator }
                ?: emptyList()

            typeArguments?.forEach { it.validate(TypeUseSite.Irrelevant(it.astNode.span, null), diagnosis) }
            if (setsExpectedTypesOfArguments && availableOverloads != null) {
                argumentsSemanticAnalysisPhase2(availableOverloads, preferredOperators, diagnosis)
            } else {
                valueArguments.forEach { it.semanticAnalysisPhase2(diagnosis) }
            }

            if (availableOverloads == null) {
                return@phase2
            }

            chosenOverload = selectPreferredOverload(preferredOperators, diagnosis)
            if (chosenOverload != null) {
                isPreferredFunctionChosen = true
            } else if (availableOverloads.candidates.isEmpty() && !preferredOverloads?.candidates.isNullOrEmpty()) {
                // it doesn't fit, but the user can only have meant that one
                chosenOverload = selectOverload(preferredOverloads, diagnosis) ?: return@phase2
                isPreferredFunctionChosen = true
            } else {
                chosenOverload = selectOverload(availableOverloads, diagnosis) ?: return@phase2
            }

            (chosenOverload!!.candidate as? BoundClassConstructor)
                ?.takeIf { it.classDef.isUnique && !declaration.span.generated }
                ?.let { diagnosis.add(UniqueClassConstructorInvocationDiagnostic(it.classDef.simpleName, declaration.span)) }

            contextAfterInvocation.trackSideEffect(CallFrameExit.Effect.InvokesFunction(chosenOverload!!.candidate.callFrameExitEffectOnInvocation))

            if (chosenOverload!!.returnType == null) {
                handleCyclicInvocation(
                    context = this,
                    action = { chosenOverload!!.candidate.semanticAnalysisPhase2(diagnosis) },
                    onCycle = {
                        diagnosis.typeDeductionError(
                            "Cannot infer return type of the call to function ${functionNameToken.value} because the inference is cyclic here. Specify the return type explicitly.",
                            declaration.span,
                        )
                    }
                )
            }

            val candidate = chosenOverload!!.candidate
            val resultMustBeIsolated = resultMustBeIsolated
            val plainUsages = candidate.parameters.parameters.zip(listOfNotNull(receiverExceptReferringType) + valueArguments)
                .map { (parameter, argument) ->
                    val parameterType = parameter.typeAtDeclarationTime
                        ?.withTypeVariables(candidate.allTypeParameters)
                        ?.instantiateFreeVariables(chosenOverload!!.unification)
                    // only what goes into an owned slot becomes part of the result
                    val isReferred = parameterType?.isReferredInSlot == true || (candidate as? BoundClassConstructor)?.initializesReferringMember(parameter) == true
                    argument to CreateReferenceValueUsage(
                        parameterType,
                        parameter.declaration.span,
                        parameter.ownershipAtDeclarationTime,
                        isInvocationArgument = true,
                        capturesIntoIsolatedGraph = resultMustBeIsolated && !isReferred,
                        modifiesOnlyThroughResultOf = this.takeIf { parameter.typeAtDeclarationTime?.mutability?.isMutable == false },
                    )
                }
            notIsolatedArgument = plainUsages.firstOrNull { (argument, usage) ->
                usage.capturesIntoIsolatedGraph && !isIsolatedValue(argument, usage) && !argument.isAutocopyNeeded(usage)
            }?.first
            val usages = checkArgumentsAlongsideMutableOwnObjects(plainUsages, diagnosis)
            argumentsBorrowFrom = usages
                .filter { (argument, usage) ->
                    !argument.isAutocopyNeeded(usage) && (usage.usageOwnership == VariableOwnership.BORROWED || (usage.isHarmlessReadReference && !usage.capturesIntoIsolatedGraph))
                }
                .flatMap { (argument, _) -> argument.borrowsFrom }
                .toSet()
            if (operandUsagesAppliedByCaller) {
                operandUsages = usages.toMap()
            } else {
                usages.forEach { (argument, usage) ->
                    val effectiveArgument = argument.applyEvaluationResultUsage(usage, diagnosis)
                    if (effectiveArgument !== argument) {
                        replaceArgument(argument, effectiveArgument)
                    }
                }
            }
        }
    }

    private var operandUsages: Map<BoundExpression<*>, ValueUsage> = emptyMap()

    internal fun replaceArgument(original: BoundExpression<*>, replacement: BoundExpression<*>) {
        if (receiverExpression === original) {
            receiverExpression = replacement
        }
        valueArguments = valueArguments.map { if (it === original) replacement else it }
        operandUsages = operandUsages.mapKeys { (argument, _) -> if (argument === original) replacement else argument }
    }

    /**
     * Phase 2 of the [valueArguments], each with the expected type that can be told from the parameters of the
     * available overloads, the receiver, and the other arguments.
     *
     * Numeric literals go last: they take any numeric type, so they adapt to what the others are. The order doesn't
     * matter for anything else, as they have no side effects.
     */
    private fun argumentsSemanticAnalysisPhase2(availableOverloads: AvailableOverloads, preferredOverloads: List<BoundFunction>, diagnosis: Diagnosis) {
        val overloads = availableOverloads.candidates.flatMap { it.overloads }
        val (numericLiterals, otherArguments) = valueArguments.withIndex().partition { (_, argument) -> isNumericLiteral(argument) }
        val analysedArguments = HashSet<Int>()

        for ((index, argument) in otherArguments) {
            // which of the functions gets invoked depends on the argument, so they have to agree on what to expect
            listOf(preferredOverloads, overloads)
                .filter { it.isNotEmpty() }
                .map { options -> options.singleOrNull()?.let { getExpectedTypeOfArgument(it, index, analysedArguments, onlyIfCertain = true) } }
                .distinct()
                .singleOrNull()
                ?.let { argument.setExpectedEvaluationResultType(it, diagnosis) }
            argument.semanticAnalysisPhase2(diagnosis)
            analysedArguments.add(index)
        }

        for ((index, argument) in numericLiterals) {
            val typeForPreferred = preferredOverloads
                .takeUnless { it.isEmpty() }
                ?.let { getExpectedTypeOfNumericLiteral(it, index, analysedArguments) }
                ?.takeIf { it is RootResolvedTypeReference && it.baseType.isCoreNumericType }
            (typeForPreferred ?: getExpectedTypeOfNumericLiteral(overloads, index, analysedArguments))
                ?.let { argument.setExpectedEvaluationResultType(it, diagnosis) }
            argument.semanticAnalysisPhase2(diagnosis)
        }
    }

    private fun isNumericLiteral(argument: BoundExpression<*>): Boolean {
        return argument is BoundNumericLiteral || (argument is BoundUnaryExpression && argument.operand is BoundNumericLiteral)
    }

    /**
     * A numeric literal can only be an argument to a parameter of a numeric type. If, among all the overloads that fit
     * the other arguments, those parameters agree on the type, the literal takes that type; just as it does when there
     * is only one overload.
     */
    private fun getExpectedTypeOfNumericLiteral(overloads: List<BoundFunction>, argumentIndex: Int, analysedArguments: Set<Int>): BoundTypeReference? {
        overloads.singleOrNull()?.let { singleOption ->
            return getExpectedTypeOfArgument(singleOption, argumentIndex, analysedArguments, onlyIfCertain = false)
        }

        val overloadsWithMatchingArity = overloads.filter { valueParametersOf(it).size == valueArguments.size }
        val fittingOverloads = overloadsWithMatchingArity
            .filter { inferFromAnalysedArguments(it, analysedArguments)?.allFit == true }
            .ifEmpty { overloadsWithMatchingArity }

        return fittingOverloads
            .mapNotNull { getExpectedTypeOfArgument(it, argumentIndex, analysedArguments, onlyIfCertain = false) as? RootResolvedTypeReference }
            .filter { it.baseType.isCoreNumericType }
            .distinctBy { it.baseType }
            .singleOrNull()
    }

    private fun valueParametersOf(candidate: BoundFunction): List<BoundParameter> {
        return candidate.parameters.parameters.dropWhile { it === candidate.parameters.declaredReceiver }
    }

    /**
     * @param onlyIfCertain what is known about the type parameters of [candidate] may be preliminary: given `a: T, b: T`,
     * the argument for `b` can still widen the `T` inferred from the one for `a`. If `true`, this function returns `null` if
     * the expected type depends on such a type parameter. That is for expressions that insist on their expected type.
     * @return the type that [candidate] expects of the argument at [argumentIndex] in [valueArguments]; `null` if it isn't
     * known. It never mentions the type parameters of [candidate], these have no meaning for the code in the argument.
     */
    private fun getExpectedTypeOfArgument(
        candidate: BoundFunction,
        argumentIndex: Int,
        analysedArguments: Set<Int>,
        onlyIfCertain: Boolean,
    ): BoundTypeReference? {
        val declaredType = valueParametersOf(candidate).getOrNull(argumentIndex)?.typeAtDeclarationTime ?: return null
        val typeWithVariables = declaredType.withTypeVariables(candidate.allTypeParameters)
        val variables = candidate.allTypeParameters.filter(typeWithVariables::mentionsTypeVariable)
        if (variables.isEmpty()) {
            return declaredType
        }

        val unification = inferFromAnalysedArguments(candidate, analysedArguments)?.unification ?: return null
        if (onlyIfCertain && !variables.all(unification::isBoundToExactlyOneType)) {
            return null
        }

        val expectedType = typeWithVariables.instantiateFreeVariables(unification)
        if (expectedType is BoundTypeArgument) {
            return expectedType.type.takeIf { expectedType.variance == TypeVariance.UNSPECIFIED }
        }
        return expectedType
    }

    /**
     * What is known about the type parameters of a candidate before all of the arguments are analysed
     * @property allFit whether all the arguments that are known already can be passed to the candidate
     */
    private data class PreliminaryInference(val unification: TypeUnification, val allFit: Boolean)

    /**
     * @param analysedArguments the indices of the [valueArguments] that have completed phase 2
     * @return `null` if [candidate] cannot be invoked with this number of arguments, or if its parameter types aren't known
     */
    private fun inferFromAnalysedArguments(candidate: BoundFunction, analysedArguments: Set<Int>): PreliminaryInference? {
        val receiver = receiverExceptReferringType
        val argumentTypes = listOfNotNull(receiver?.let { receiverTypeForDispatch }) +
            valueArguments.mapIndexed { index, argument -> if (index in analysedArguments) argument.type else null }
        val parameterTypes = candidate.parameterTypes
        if (candidate.declaresReceiver != (receiver != null) || parameterTypes.size != argumentTypes.size || parameterTypes.any { it == null }) {
            return null
        }

        var allFit = true
        var unification = unifyExplicitTypeArguments(candidate)
        for ((parameterType, argumentType) in parameterTypes.zip(argumentTypes)) {
            if (argumentType == null) {
                continue
            }
            val withArgument = parameterType!!.withTypeVariables(candidate.allTypeParameters).unify(argumentType, declaration.span, unification)
            if (withArgument.getErrorsNotIn(unification).any()) {
                // reported when the overload is selected
                allFit = false
            } else {
                unification = withArgument
            }
        }

        return PreliminaryInference(plusExpectedEvaluationResultType(candidate, unification), allFit)
    }

    private val spanOfTypeArguments: Span get() = typeArguments
        ?.mapNotNull { it.astNode.span }
        ?.reduceOrNull(Span::rangeTo)
        ?: declaration.span

    private fun unifyExplicitTypeArguments(candidate: BoundFunction): TypeUnification = TypeUnification.fromExplicit(
        candidate.allTypeParameters,
        candidate.declaredTypeParameters,
        typeArguments,
        spanOfTypeArguments,
        allowMissingTypeArguments = true,
        capturableParameters = if (candidate.declaresReceiver) {
            candidate.allTypeParameters.toSet() - candidate.declaredTypeParameters.toSet()
        } else {
            emptySet()
        },
    )

    /** @return the return type of [candidate] for this invocation, with [TypeVariable]s for its type parameters */
    private fun returnTypeWithVariables(candidate: BoundFunction): BoundTypeReference? {
        val receiverType = receiverExceptReferringType?.let { receiverTypeForDispatch }
        return candidate.returnType
            ?.let { returnType -> limitedThroughReceiver(returnType, candidate, receiverType) }
            ?.withTypeVariables(candidate.allTypeParameters)
    }

    private fun plusExpectedEvaluationResultType(candidate: BoundFunction, unification: TypeUnification): TypeUnification {
        val expectedType = expectedEvaluationResultType ?: return unification
        val returnType = returnTypeWithVariables(candidate) ?: return unification
        return unification.plusExpectedType(returnType, expectedType, declaration.span)
    }

    /**
     * What a function gives back from the type arguments of its receiver has no more mutability than the receiver it
     * is invoked on; see [compiler.ast.type.SlotOwnership.OWNED]
     */
    private fun limitedThroughReceiver(returnType: BoundTypeReference, candidate: BoundFunction, receiverType: BoundTypeReference?): BoundTypeReference {
        if (!candidate.declaresReceiver || receiverType == null) {
            return returnType
        }
        val carrier = BoundTypeReference.mutabilityCarrier(context, receiverType)
        if (carrier.mutabilityParameter == null && carrier.mutability != TypeMutability.READONLY && carrier.mutability != TypeMutability.IMMUTABLE) {
            return returnType
        }
        val parametersOfReceiver = candidate.allTypeParameters.toSet() - candidate.declaredTypeParameters.toSet()
        return returnType.withParametersLimitedThrough(parametersOfReceiver, carrier)
    }

    /**
     * A function that is passed an `own` object it may change may store the other arguments in it. So these have to be
     * isolated, see [isIsolatedValue], unless they are that same object, or the function only borrows them: what it
     * borrows it cannot store anywhere.
     * @return [usages], with [ValueUsage.capturesIntoIsolatedGraph] where the arguments have to be isolated
     */
    private fun checkArgumentsAlongsideMutableOwnObjects(
        usages: List<Pair<BoundExpression<*>, CreateReferenceValueUsage>>,
        diagnosis: Diagnosis,
    ): List<Pair<BoundExpression<*>, CreateReferenceValueUsage>> {
        val mutableOwnObjects = usages
            .filter { (argument, usage) ->
                usage.usageOwnership == VariableOwnership.BORROWED && usage.mayMutate
                    && argument.borrowsFrom.isNotEmpty() && argument.type?.holdsOnlyConst() != true
            }
            .map { it.first }
        if (mutableOwnObjects.isEmpty()) {
            return usages
        }

        val ownVariables = mutableOwnObjects.flatMap { it.borrowsFrom }.toSet()
        val ownObjectDescription = describeOwnObjectGraph(ownVariables)
        return usages.map { (argument, usage) ->
            if (usage.usageOwnership == VariableOwnership.BORROWED) {
                // what the function only borrows, it cannot store in the own object
                return@map argument to usage
            }
            if (usage.usedAsType?.isReferredInSlot == true) {
                // it can go into referring slots only
                return@map argument to usage
            }
            val isolatingUsage = usage.copy(capturesIntoIsolatedGraph = true)
            val isSameObject = argument.borrowsFrom.any { it in ownVariables }
            if (!isSameObject && !isIsolatedValue(argument, isolatingUsage) && !argument.isAutocopyNeeded(isolatingUsage)) {
                diagnosis.add(ValueNotIsolatedDiagnostic(
                    ValueNotIsolatedDiagnostic.Reason.PassedAlongsideOwnObject(ownObjectDescription),
                    argument.declaration.span,
                    argument.notIsolatedBecause,
                ))
            }
            argument to isolatingUsage
        }
    }

    /**
     * Whether the function returns an `own` value that may consist of what is passed to it, without a body that
     * would be checked to keep that value isolated: constructors and intrinsic functions. Its result is then only
     * `own` if all arguments are isolated (see [isIsolatedValue]), and `mut` otherwise.
     */
    private val resultMustBeIsolated: Boolean get() {
        val candidate = chosenOverload?.candidate ?: return false
        if (candidate !is BoundClassConstructor && !candidate.attributes.impliesNoBody) {
            return false
        }
        val returnType = chosenOverload?.returnType ?: candidate.returnType ?: return false
        return returnType.mutability == TypeMutability.OWN && !returnType.isTokenByBaseType() && !returnType.holdsOnlyConst()
    }

    /** see [resultMustBeIsolated] */
    private var notIsolatedArgument: BoundExpression<*>? = null
    private val demotesOwnResult: Boolean get() = notIsolatedArgument != null

    override val notIsolatedBecause: List<SourceHint> get() {
        val argument = notIsolatedArgument ?: return emptyList()
        return listOf(SourceHint(
            argument.declaration.span,
            "${functionNameToken.value} is given a value here that is not isolated, so its result is mut, not own",
        )) + argument.notIsolatedBecause
    }

    /** for [operandUsagesAppliedByCaller]: whether phase 2 sets the expected types of the [valueArguments] before analysing them */
    var setsExpectedTypesOfArguments = true
        set(value) {
            seanHelper.requirePhase2NotDone()
            field = value
        }

    /** with [operandUsagesAppliedByCaller]: the usage of the receiver as an argument to the chosen function, after phase 2 */
    val receiverUsage: ValueUsage? get() = receiverExceptReferringType?.let(operandUsages::get)

    /** with [operandUsagesAppliedByCaller]: the usages of the [valueArguments] by the chosen function, after phase 2 */
    val argumentUsages: List<ValueUsage?> get() = valueArguments.map(operandUsages::get)

    private fun collectOverloadCandidates(functionName: String): AvailableOverloads {
        assert((receiverExpression == null) xor (receiverExpression?.type != null))

        val candidateConstructors: Collection<BoundOverloadSet<*>>? = if (receiverExpression != null) null else {
            context.resolveBaseType(functionName)
                .distinct()
                .filterNot { it.isAtom }
                .mapNotNull { it.constructor }
                .map { BoundOverloadSet.fromSingle(it) }
                .toList()
                .takeUnless { it.isEmpty() }
        }
        val candidateTopLevelFunctions = context.getToplevelFunctionOverloadSetsBySimpleName(functionName).distinct()
        val candidateMemberFunctions = receiverTypeForDispatch?.findMemberFunction(functionName) ?: emptySet()

        val allCandidates = (candidateConstructors ?: emptySet()) + candidateTopLevelFunctions + candidateMemberFunctions

        return AvailableOverloads(
            allCandidates,
            candidateConstructors != null,
            candidateTopLevelFunctions.isNotEmpty(),
        )
    }

    /**
     * Selects one of [candidates] if it takes the arguments. The mutability and nullability of the receiver don't
     * matter for that; if these are the problem, that gets reported.
     * @return `null` if none of the [candidates] takes the arguments
     */
    private fun selectPreferredOverload(candidates: List<BoundFunction>, diagnosis: Diagnosis): OverloadCandidateEvaluation? {
        val receiver = receiverExceptReferringType ?: return null
        if (candidates.isEmpty() || valueArguments.any { it.type == null }) {
            return null
        }

        val idealReceiverType = receiverTypeForDispatch!!
            .withMutability(TypeMutability.OWN)
            .withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
        val fittingCandidates = candidates.asSequence()
            .evaluateInvocationCandidates(receiver, idealReceiverType)
            .filter { it.isLegalCandidate }
            .map { it.candidate }
            .distinct()
            .toList()
        if (fittingCandidates.isEmpty()) {
            return null
        }

        val evaluations = fittingCandidates.asSequence().evaluateInvocationCandidates(receiver).toSet()
        val legalMatches = evaluations.filter { it.isLegalCandidate }
        if (legalMatches.size > 1 || (legalMatches.isEmpty() && evaluations.size > 1)) {
            return disambiguate(legalMatches.ifEmpty { evaluations.toList() }, evaluations, diagnosis)
        }

        return legalMatches.singleOrNull()
            ?: evaluations.single().also { it.unification.diagnosticsForReporting().forEach(diagnosis::add) }
    }

    /**
     * Selects one of the given overloads, including ones that are not a legal match if there are no legal alternatives.
     * Also performs the following checks and reports accordingly:
     * * absolutely no candidate available to evaluate
     * * of the evaluated constructors or functions, none match
     * * if there is only one overload to pick from, forwards any diagnostics from evaluating that candidate
     */
    private fun selectOverload(overloadCandidates: AvailableOverloads, diagnosis: Diagnosis): OverloadCandidateEvaluation? {
        if (valueArguments.any { it.type == null}) {
            // resolving the overload does not make sense if not all parameter types can be deducted
            // note that for erroneous type references, the parameter type will be a non-null UnresolvedType
            // so in that case we can still continue
            return null
        }

        val receiver = receiverExpression
        if (receiver != null && receiver.type == null) {
            // same goes for the receiver
            return null
        }

        val (allCandidates, constructorsConsidered, anyTopLevelFunctions) = overloadCandidates

        if (allCandidates.isEmpty()) {
            diagnosis.noMatchingFunctionOverload(context, functionNameToken, receiverTypeForDispatch, valueArguments, false, emptyList())
            return null
        }

        val evaluations = allCandidates.evaluateInvocationCandidates(
            // for static member fns, receiverExpression helps discover them. But for the actual invocation,
            // the receiver stops to matter
            receiverExceptReferringType,
        ).toSet()

        val legalMatches = evaluations.filter { it.isLegalCandidate }
        if (legalMatches.isEmpty() && !constructorsConsidered) {
            val missingArguments = findMissingArgumentsForSoleCandidate(allCandidates)
            if (missingArguments != null) {
                diagnosis.missingCallArguments(
                    context,
                    functionNameToken,
                    receiverTypeForDispatch,
                    valueArguments,
                    missingArguments,
                )
                return null
            }
        }

        if (evaluations.isEmpty()) {
            // TODO: pass on the mismatch reason for all candidates?
            if (constructorsConsidered) {
                diagnosis.unresolvableConstructor(
                    functionNameToken,
                    valueArguments,
                    anyTopLevelFunctions,
                )
            } else {
                diagnosis.noMatchingFunctionOverload(
                    context,
                    functionNameToken,
                    receiverTypeForDispatch,
                    valueArguments,
                    anyTopLevelFunctions,
                    emptyList(),
                )
            }

            return null
        }

        when (legalMatches.size) {
            0 -> {
                val (applicableInvalidCandidates, inapplicableCandidates) = evaluations.partition { it.inapplicableReason == null }
                if (applicableInvalidCandidates.size == 1) {
                    val singleEval = applicableInvalidCandidates.single()
                    // if there is only a single candidate, the errors found in validating are 100% applicable to be shown to the user
                    singleEval.unification.diagnosticsForReporting()
                        .also { diags ->
                            check(diags.any { it.severity >= Diagnostic.Severity.ERROR }) {
                                "Cannot choose overload to invoke, but evaluation of single overload candidate didn't yield any error -- what?"
                            }
                        }
                        .forEach(diagnosis::add)

                    return singleEval
                }

                val disjointParameterIndices = applicableInvalidCandidates.indicesOfDisjointlyTypedParameters().toSet()
                val reducedEvaluations =
                    applicableInvalidCandidates.filter { it.indicesOfParametersWithMismatchingBaseType.none { it in disjointParameterIndices } }
                if (reducedEvaluations.size == 1) {
                    val singleEval = reducedEvaluations.single()
                    singleEval.unification.diagnosticsForReporting().forEach(diagnosis::add)
                    return singleEval
                } else {
                    diagnosis.noMatchingFunctionOverload(
                        context,
                        functionNameToken,
                        receiverTypeForDispatch,
                        valueArguments,
                        functionDeclaredAtAll = true,
                        inapplicableCandidates.map { it.inapplicableReason!! }
                    )
                    return applicableInvalidCandidates.firstOrNull()
                }
            }
            1 -> return legalMatches.single()
            else -> return disambiguate(legalMatches, evaluations, diagnosis)
        }
    }

    /** Returns all omitted trailing parameters when name or prefix resolution leaves one candidate. */
    private fun findMissingArgumentsForSoleCandidate(
        allCandidates: Collection<BoundOverloadSet<*>>,
    ): List<BoundParameter>? {
        val candidates = allCandidates.flatMap { it.overloads }.distinct()
        val onlyCandidate = candidates.singleOrNull()
        if (onlyCandidate != null) {
            if (onlyCandidate.declaresReceiver != (receiverExceptReferringType != null)) {
                return null
            }
            return valueParametersOf(onlyCandidate)
                .drop(valueArguments.size)
                .takeIf { it.isNotEmpty() }
        }

        return allCandidates.asSequence()
            .flatMap { it.overloads }
            .evaluateInvocationCandidates(
                receiverExceptReferringType,
                allowMissingArguments = true,
            )
            .toSet()
            .filter { it.isLegalCandidate }
            .distinctBy { it.candidate }
            .singleOrNull()
            ?.missingArguments
            ?.takeIf { it.isNotEmpty() }
    }

    /** @param matches at least two of [evaluations], all of which could be invoked */
    private fun disambiguate(
        matches: List<OverloadCandidateEvaluation>,
        evaluations: Collection<OverloadCandidateEvaluation>,
        diagnosis: Diagnosis,
    ): OverloadCandidateEvaluation? {
        if (matches.all { it.candidate is InheritedBoundMemberFunction }) {
            matches
                .map { it.candidate as InheritedBoundMemberFunction }
                .let(InheritedBoundMemberFunction::closestCommonOverriddenFunction)
                ?.let { commonOverriddenFn ->
                    sequenceOf(commonOverriddenFn).evaluateInvocationCandidates(receiverExceptReferringType).firstOrNull()
                }
                ?.let { return it }
        }
        diagnosis.ambiguousInvocation(
            this,
            evaluations
                .filter { it.inapplicableReason == null }
                .map { it.candidate }
        )
        return matches.firstOrNull()
    }

    private fun Iterable<BoundOverloadSet<*>>.evaluateInvocationCandidates(receiver: BoundExpression<*>?): Sequence<OverloadCandidateEvaluation> {
        return this.asSequence()
            .flatMap { it.overloads }
            .evaluateInvocationCandidates(receiver)
    }

    private fun Sequence<BoundFunction>.evaluateInvocationCandidates(
        receiver: BoundExpression<*>?,
        receiverType: BoundTypeReference? = if (receiver == null) null else receiverTypeForDispatch,
        allowMissingArguments: Boolean = false,
    ): Sequence<OverloadCandidateEvaluation> {
        check((receiver != null) xor (receiver?.type == null))
        val argumentsIncludingReceiver = listOfNotNull(receiver) + valueArguments
        val argumentTypesIncludingReceiver = listOfNotNull(receiverType) + valueArguments.map { it.type!! }

        return this
            // filter by (declared receiver)
            .filter { candidateFn -> (receiverType != null) == candidateFn.declaresReceiver }
            // filter by incompatible number of parameters; the diagnostic-only pass also retains omitted trailing arguments
            .filter { candidateFn ->
                candidateFn.parameters.parameters.size == argumentsIncludingReceiver.size ||
                    (allowMissingArguments && candidateFn.parameters.parameters.size > argumentsIncludingReceiver.size)
            }
            .mapNotNull { candidateFn ->
                if (candidateFn.parameterTypes.any { it == null }) {
                    // types not fully resolved, don't consider
                    return@mapNotNull null
                }

                val missingArguments = if (allowMissingArguments) {
                    valueParametersOf(candidateFn).drop(valueArguments.size)
                } else {
                    emptyList()
                }
                val returnTypeWithVariables = returnTypeWithVariables(candidateFn)

                @Suppress("UNCHECKED_CAST") // the check is right above
                val rightSideTypes = (candidateFn.parameterTypes as List<BoundTypeReference>)
                    .map { it.withTypeVariables(candidateFn.allTypeParameters) }
                check(rightSideTypes.size >= argumentsIncludingReceiver.size)

                val indicesOfErroneousParameters = ArrayList<Int>(argumentsIncludingReceiver.size)
                val indicesOfParametersWithMismatchingBaseType = ArrayList<Int>(argumentsIncludingReceiver.size)
                val unificationBeforeParameters = unifyExplicitTypeArguments(candidateFn)
                val unificationAfterParameters = argumentsIncludingReceiver
                    .zip(argumentTypesIncludingReceiver)
                    .zip(rightSideTypes)
                    .foldIndexed(unificationBeforeParameters) { parameterIndex, carryUnification, (argumentAndType, parameterType) ->
                        val (argument, argumentType) = argumentAndType
                        val unificationAfterParameter = parameterType.unify(argumentType, argument.declaration.span, carryUnification)
                        if (unificationAfterParameter.getErrorsNotIn(carryUnification).any()) {
                            indicesOfErroneousParameters.add(parameterIndex)
                            if (!(argumentType.baseTypeOfLowerBound isSubtypeOf parameterType.baseTypeOfLowerBound)) {
                                indicesOfParametersWithMismatchingBaseType.add(parameterIndex)
                            }
                        }
                        unificationAfterParameter
                    }
                    .let { unificationAfterParameters ->
                        // what a mismatched argument would have told about a variable is missing; see plusErroneous
                        val variablesOfErroneousParameters = indicesOfErroneousParameters.flatMap { index ->
                            candidateFn.allTypeParameters.filter { rightSideTypes[index].mentionsTypeVariable(it) }
                        }
                        unificationAfterParameters.plusErroneous(variablesOfErroneousParameters)
                    }
                val unificationAfterExpectedType = plusExpectedEvaluationResultType(candidateFn, unificationAfterParameters)
                val unification = if (missingArguments.isEmpty()) {
                    unificationAfterExpectedType.plusFinalValueChecks(declaration.span)
                } else {
                    // Missing arguments may still provide the information needed by the final checks.
                    unificationAfterExpectedType
                }

                val inapplicableReason = when (val inspectResult = candidateFilter?.inspect(candidateFn)) {
                    null, Result.Applicable -> null
                    is Result.Inapplicable -> inspectResult.reason
                }

                val allDisambiguatingArgumentsAreErrorFree = if (disambiguationBehavior == DisambiguationBehavior.AllParametersDisambiguate) {
                    indicesOfErroneousParameters.isEmpty()
                } else {
                    indicesOfErroneousParameters.none { erroneousParamIndex ->
                        val param = candidateFn.parameters.parameters[erroneousParamIndex]
                        disambiguationBehavior.shouldDisambiguateOnParameter(candidateFn, param, erroneousParamIndex.toUInt())
                    }
                }

                OverloadCandidateEvaluation(
                    candidateFn,
                    unification,
                    // an element a ref slot is instantiated with, read from it, is just a value
                    returnTypeWithVariables?.instantiateFreeVariables(unification)?.let { if (it is BoundTypeArgument && it.variance == TypeVariance.UNSPECIFIED) it.type else it },
                    indicesOfErroneousParameters,
                    indicesOfParametersWithMismatchingBaseType,
                    inapplicableReason,
                    isLegalCandidate = unificationBeforeParameters.diagnostics.none { it.severity >= Diagnostic.Severity.ERROR }
                        && inapplicableReason == null
                        && allDisambiguatingArgumentsAreErrorFree
                        && unification.getErrorsNotIn(unificationAfterExpectedType).none(),
                    missingArguments = missingArguments,
                )
            }
    }

    private var nothrowBoundary: NothrowViolationDiagnostic.SideEffectBoundary? = null
    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        this.nothrowBoundary = boundary
        receiverExpression?.setNothrow(boundary)
        valueArguments.forEach { it.setNothrow(boundary) }
    }

    private var resultBorrowsFromArguments = true

    /** Marks a compiler-inserted copy result as independent of the receiver for capture analysis. */
    internal fun markResultAsNotBorrowing() {
        resultBorrowsFromArguments = false
    }

    override val borrowsFrom: Set<BoundVariable> get() {
        if (!resultBorrowsFromArguments) {
            return emptySet()
        }
        val type = type ?: return emptySet()
        if (type.mutability == TypeMutability.OWN || !type.canChangeThrough) {
            return emptySet()
        }
        return argumentsBorrowFrom
    }

    /**
     * the [BoundExpression.borrowsFrom] of the arguments that the function borrows, or captures as a `read` reference
     * only: it may give back a part of them
     */
    private var argumentsBorrowFrom: Set<BoundVariable> = emptySet()

    private var evaluationResultUsage: ValueUsage? = null
    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        // a function return type can always be captured and purity is checked fully
        // inside the function implementation.
        evaluationResultUsage = valueUsage
    }

    /** whether the value returned from the function is modified by the code using it, see [ValueUsage.modifiesValue] */
    val isResultModified: Boolean get() = evaluationResultUsage?.modifiesValue == true

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            evaluationResultUsage?.let { usage ->
                val borrowedFrom = borrowsFrom
                if (escapesOwnObjectGraph(borrowedFrom, usage)) {
                    diagnosis.add(OwnDerivedValueCapturedDiagnostic(describeOwnObjectGraph(borrowedFrom), declaration.span))
                }
            }
            notIsolatedArgument?.let { argument ->
                val neededMutability = evaluationResultUsage?.usedAsType?.mutability
                if (neededMutability == TypeMutability.OWN || neededMutability == TypeMutability.IMMUTABLE) {
                    // the result would be own if not for this argument
                    diagnosis.add(NotIsolatedArgumentDiagnostic(
                        "the result of ${functionNameToken.value}",
                        argument.declaration.span,
                        argument.notIsolatedBecause,
                    ))
                }
            }
            receiverExpression?.semanticAnalysisPhase3(diagnosis)

            valueArguments.forEach { it.semanticAnalysisPhase3(diagnosis) }
            functionToInvoke?.let { targetFn ->
                targetFn.validateAccessFrom(functionNameToken.span, diagnosis)
                nothrowBoundary?.let { nothrowBoundary ->
                    if (targetFn.callFrameExitEffectOnInvocation.throws != CallFrameExit.Occurrence.NEVER) {
                        diagnosis.nothrowViolatingInvocation(this, nothrowBoundary)
                    }
                }
            }
        }
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        seanHelper.requirePhase2Done()

        receiverExpression?.visitReadsBeyond(boundary, visitor)
        valueArguments.forEach { it.visitReadsBeyond(boundary, visitor) }
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        seanHelper.requirePhase2Done()

        receiverExpression?.visitWritesBeyond(boundary, visitor)
        valueArguments.forEach { it.visitWritesBeyond(boundary, visitor) }
    }

    private var expectedEvaluationResultType: BoundTypeReference? = null

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        seanHelper.requirePhase2NotDone()
        expectedEvaluationResultType = type
    }

    override val isEvaluationResultReferenceCounted = true
    override val isEvaluationResultAnchored = false
    override val isCompileTimeConstant: Boolean
        get() {
            val localDispatchedFunction = functionToInvoke ?: return false
            if (localDispatchedFunction.attributes.externalAttribute != null) {
                // what an external function does is not known to the compiler
                return false
            }
            val receiverIsConstant = receiverExpression?.isCompileTimeConstant ?: true
            return receiverIsConstant && valueArguments.all { it.isCompileTimeConstant }
        }

    private fun buildBackendIrInvocation(
        arguments: List<IrTemporaryValueReference>,
        landingpad: IrInvocationExpression.Landingpad?,
    ): IrInvocationExpression {
        val isCallOnAbstractType = receiverTypeForDispatch?.baseTypeOfLowerBound?.kind?.allowsSubtypes == true
        val fn = functionToInvoke!!
        val returnType = returnTypeOfInvokedFunction!!.toBackendIr()
        val irResolvedTypeArgs = chosenOverload!!.unification.bindings
            .associate { (parameter, binding) -> parameter.name to binding.toBackendIr() }

        // TODO: doesn't this lead to static dispatch when calling methods on generic types??
        if (fn is BoundMemberFunction && fn.isVirtual!! && isCallOnAbstractType) {
            check(receiverExceptReferringType != null)
            return IrDynamicDispatchFunctionInvocationImpl(
                arguments.first(),
                fn.toBackendIr(),
                arguments,
                irResolvedTypeArgs,
                fn.computeTypeArgumentsByRootFunction(receiverTypeForDispatch!!, irResolvedTypeArgs, declaration.span),
                returnType,
                landingpad,
            )
        }

        return IrStaticDispatchFunctionInvocationImpl(
            functionToInvoke!!.toBackendIr(),
            arguments,
            irResolvedTypeArgs,
            returnType,
            landingpad,
        )
    }

    override fun toBackendIrExpression(): IrExpression = toBackendIrExpression { emptyList() }
    fun toBackendIrExpression(buildAdditionalResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable>): IrImplicitEvaluationExpression {
        if (!skipsInvocationOnNullReceiver) {
            return buildInvocationIr(
                listOfNotNull(receiverExceptReferringType).map { it.prepareAsArgument() },
                buildAdditionalResultCleanup,
            )
        }

        // receiver?.fn(args) evaluates to: if isNull(receiver) null else fn(receiver, args)
        val nullSafeIr = buildNullSafeInvocationIr(buildAdditionalResultCleanup)
        val irType = type!!.toBackendIr()
        val nullTemporary = IrCreateTemporaryValueImpl(IrNullLiteralExpressionImpl(irType))
        // the result of an invocation is always owned
        val nullableResultTemporary = convertOwnedValue(nullSafeIr.invocation.implicitValue.declaration, irType)
        val resultTemporary = IrCreateTemporaryValueImpl(IrIfExpressionImpl(
            nullSafeIr.receiverIsNull,
            IrImplicitEvaluationExpressionImpl(
                IrCodeChunkImpl(listOf(nullTemporary)),
                IrTemporaryValueReferenceImpl(nullTemporary),
            ),
            IrImplicitEvaluationExpressionImpl(
                IrCodeChunkImpl(listOf(nullSafeIr.invocation.code, nullableResultTemporary)),
                IrTemporaryValueReferenceImpl(nullableResultTemporary),
            ),
            irType,
        ))

        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(nullSafeIr.evaluateReceiver + resultTemporary),
            IrTemporaryValueReferenceImpl(resultTemporary),
        )
    }

    override fun toBackendIrStatement(): IrExecutable {
        val dropResult: (IrTemporaryValueReference) -> List<IrExecutable> = { listOf(IrDropStrongReferenceStatementImpl(it)) }
        if (!skipsInvocationOnNullReceiver) {
            return toBackendIrExpression(dropResult).code
        }

        // receiver?.fn(args) as a statement is: if not isNull(receiver) { fn(receiver, args) }
        val nullSafeIr = buildNullSafeInvocationIr(dropResult)
        return IrCodeChunkImpl(nullSafeIr.evaluateReceiver + IrConditionalBranchImpl(
            nullSafeIr.receiverIsNull,
            IrCodeChunkImpl(emptyList()),
            nullSafeIr.invocation.code,
        ))
    }

    /**
     * @param preparedReceiver the receiver, if any. Must be prepared by the caller because the receiver might be
     * evaluated before the code returned by this function, see [buildNullSafeInvocationIr].
     */
    private fun buildInvocationIr(
        preparedReceiver: List<PreparedInvocationArgument>,
        buildAdditionalResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable>,
    ): IrImplicitEvaluationExpression {
        return buildGenericInvocationLikeIrWithPreparedArguments(
            context,
            declaration.span,
            preparedReceiver + valueArguments.prepareAsArguments(contextBeforeInvocation, preparedReceiver),
            ::buildBackendIrInvocation,
            buildResultCleanup = { resultTemporary ->
                val unreachable = when {
                    functionToInvoke!!.callFrameExitEffectOnInvocation.throws == CallFrameExit.Occurrence.GUARANTEED -> {
                        listOf(IrUnreachableStatementImpl("function $functionToInvoke reports that it is guaranteed to throw", true))
                    }
                    functionToInvoke!!.returnType!!.isNonNullableNothing -> {
                        listOf(IrUnreachableStatementImpl("function $functionToInvoke returns emerge.core.Nothing!", true))
                    }
                    else -> emptyList()
                }

                unreachable + buildAdditionalResultCleanup(resultTemporary)
            },
            assumeNothrow = functionToInvoke!!.attributes.isDeclaredNothrow,
        )
    }

    private fun buildNullSafeInvocationIr(buildAdditionalResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable>): NullSafeInvocationIr {
        check(skipsInvocationOnNullReceiver)
        val receiver = receiverExceptReferringType!!.prepareAsArgument()
        val receiverIsNull = IrCreateTemporaryValueImpl(IrIsNullExpressionImpl(receiver.reference, context.swCtx))

        // the receiver is evaluated before the null-check; only its cleanup is part of the invocation
        val receiverInInvocation = PreparedInvocationArgument(
            prepareCode = emptyList(),
            // known not to be null at this point
            reference = IrTemporaryValueReferenceImpl(receiver.reference.declaration, receiverTypeForDispatch!!.toBackendIr()),
            cleanupCode = receiver.cleanupCode,
            span = receiver.span,
        )

        return NullSafeInvocationIr(
            receiver.prepareCode + receiverIsNull,
            IrTemporaryValueReferenceImpl(receiverIsNull),
            buildInvocationIr(listOf(receiverInInvocation), buildAdditionalResultCleanup),
        )
    }

    private class NullSafeInvocationIr(
        /** evaluates the receiver and checks whether it is null */
        val evaluateReceiver: List<IrExecutable>,
        /** whether the receiver is null, is defined after [evaluateReceiver] */
        val receiverIsNull: IrTemporaryValueReference,
        /** the invocation itself, given that [receiverIsNull] is false */
        val invocation: IrImplicitEvaluationExpression,
    )

    /**
     * The name of an alternative to [functionNameToken], for operators. If a function with this name and the `operator`
     * modifier takes the arguments, it is invoked, whether or not one with the regular name would do so, too.
     */
    class PreferredFunction(
        val name: String,
        /** invoked after phase 2 of the receiver; if it returns false, only the regular name is considered */
        val isApplicable: () -> Boolean,
    )

    class NullSafeAccess(
        /** the `?.` operator */
        val accessOperatorToken: OperatorToken,
        /**
         * Derived conditionally from the [BoundExpression.modifiedContext] of the receiver: the arguments are evaluated
         * and the function is invoked only if the receiver is not null.
         */
        val contextWhenReceiverNotNull: MutableExecutionScopedCTContext,
    )

    /**
     * Used to filter the available functions before selecting one to invoke. The [Result.Inapplicable.reason]s
     * will be reported back to the user to provide a better understanding of the problem.
     */
    fun interface CandidateFilter {
        /**
         * Inspects the given candidate function and returns info on how to treat this candidate.
         */
        fun inspect(candidate: BoundFunction): Result

        sealed interface Result {
            object Applicable : Result
            class Inapplicable(val reason: InvocationCandidateNotApplicableDiagnostic) : Result
        }
    }

    fun interface DisambiguationBehavior {
        /**
         * @return whether the parameter [parameter] of candidate [candidate] (which is at index [parameterIndex], 0 being a possible receiver),
         * should contribute to disambiguation.
         */
        fun shouldDisambiguateOnParameter(candidate: BoundFunction, parameter: BoundParameter, parameterIndex: UInt): Boolean

        object AllParametersDisambiguate : DisambiguationBehavior {
            override fun shouldDisambiguateOnParameter(
                candidate: BoundFunction,
                parameter: BoundParameter,
                parameterIndex: UInt
            ): Boolean {
                return true
            }
        }
    }
}

private data class AvailableOverloads(
    val candidates: Collection<BoundOverloadSet<*>>,
    val constructorsConsidered: Boolean,
    val anyTopLevelFunctions: Boolean,
)

private data class OverloadCandidateEvaluation(
    val candidate: BoundFunction,
    val unification: TypeUnification,
    val returnType: BoundTypeReference?,
    val indicesOfErroneousParameters: Collection<Int>,
    /**
     * Subset of [indicesOfErroneousParameters]
     */
    val indicesOfParametersWithMismatchingBaseType: Collection<Int>,
    val inapplicableReason: InvocationCandidateNotApplicableDiagnostic?,
    val isLegalCandidate: Boolean,
    val missingArguments: List<BoundParameter> = emptyList(),
)

private fun Collection<OverloadCandidateEvaluation>.indicesOfDisjointlyTypedParameters(): Sequence<Int> {
    if (isEmpty()) {
        return emptySequence()
    }

    return (0 until first().candidate.parameters.parameters.size).asSequence()
        .filter { parameterIndex ->
            val parameterTypesAtIndex = this.map { it.candidate.parameters.parameters[parameterIndex] }
            parameterTypesAtIndex.nonDisjointPairs().none()
        }
}

internal class IrStaticDispatchFunctionInvocationImpl(
    override val function: IrFunction,
    override val arguments: List<IrTemporaryValueReference>,
    override val typeArgumentsAtCallSite: Map<String, IrType>,
    override val evaluatesTo: IrType,
    override val landingpad: IrInvocationExpression.Landingpad?,
) : IrStaticDispatchFunctionInvocationExpression

internal class IrDynamicDispatchFunctionInvocationImpl(
    override val dispatchOn: IrTemporaryValueReference,
    override val function: IrMemberFunction,
    override val arguments: List<IrTemporaryValueReference>,
    override val typeArgumentsAtCallSite: Map<String, IrType>,
    override val typeArgumentsByRootFunction: Map<IrMemberFunction, Map<String, IrType>>,
    override val evaluatesTo: IrType,
    override val landingpad: IrInvocationExpression.Landingpad?,
) : IrDynamicDispatchFunctionInvocationExpression

/**
 * An argument to an invocation, evaluated into a temporary.
 */
internal class PreparedInvocationArgument(
    /** evaluates the argument; [reference] is defined after this code */
    val prepareCode: List<IrExecutable>,
    /** the argument value */
    val reference: IrTemporaryValueReference,
    /** to be executed after the invocation has returned */
    val cleanupCode: List<IrExecutable>,
    val span: Span,
)

internal fun BoundExpression<*>.prepareAsArgument(): PreparedInvocationArgument {
    val temporary = IrCreateTemporaryValueImpl(toBackendIrExpression())
    val prepareCode = ArrayList<IrExecutable>(2)
    val cleanupCode = ArrayList<IrExecutable>(1)
    prepareCode.add(temporary)
    if (!isEvaluationResultAnchored) {
        if (!isEvaluationResultReferenceCounted) {
            // refcount to keep alive during the evaluation of subsequent temporaries
            prepareCode.add(IrCreateStrongReferenceStatementImpl(temporary))
        }
        // use of the temporary is over after the call, drop the reference
        cleanupCode.add(IrDropStrongReferenceStatementImpl(temporary))
    } // else: if anchored we don't need to refcount the temporary

    return PreparedInvocationArgument(prepareCode, IrTemporaryValueReferenceImpl(temporary), cleanupCode, declaration.span)
}

/**
 * [prepareAsArgument] for all the arguments. If evaluating one of them leaves the invocation, those before it are cleaned up.
 * @param context the one that the first argument was bound to, or that it derives from
 * @param preparedBefore the arguments that are evaluated before these
 */
private fun List<BoundExpression<*>>.prepareAsArguments(
    context: ExecutionScopedCTContext,
    preparedBefore: List<PreparedInvocationArgument> = emptyList(),
): List<PreparedInvocationArgument> = context.holdingTemporaries { temporaries ->
    preparedBefore.forEach { temporaries.hold(it.span, it.cleanupCode) }
    map { argument ->
        argument.prepareAsArgument().also { temporaries.hold(it.span, it.cleanupCode) }
    }
}

/**
 * common base for [buildGenericInvocationLikeIr] and [buildNothrowInvocationLikeIr]
 */
private fun buildInvocationLikeIrInternal(
    arguments: List<PreparedInvocationArgument>,
    buildActualCall: (arguments: List<IrTemporaryValueReference>, argumentsCleanupCode: List<IrExecutable>) -> IrExpression,
    buildResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable>,
): IrImplicitEvaluationExpression {
    val prepareArgumentsCode = arguments.flatMap { it.prepareCode }
    val cleanUpArgumentsCode = arguments.flatMap { it.cleanupCode }

    val returnValueTemporary = IrCreateTemporaryValueImpl(
        buildActualCall(
            arguments.map { it.reference },
            cleanUpArgumentsCode,
        )
    )
    val returnValueTemporaryRef = IrTemporaryValueReferenceImpl(returnValueTemporary)
    val cleanupCode = buildResultCleanup(returnValueTemporaryRef)
    return IrImplicitEvaluationExpressionImpl(
        IrCodeChunkImpl(prepareArgumentsCode + returnValueTemporary + cleanUpArgumentsCode + cleanupCode),
        returnValueTemporaryRef,
    )
}

/**
 * like [buildGenericInvocationLikeIr], but assumes the caller knows the invocation is nothrow
 */
internal fun buildNothrowInvocationLikeIr(
    boundArgumentExprs: List<BoundExpression<*>>,
    buildActualCall: (arguments: List<IrTemporaryValueReference>) -> IrExpression,
    buildResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable> = { emptyList() },
): IrImplicitEvaluationExpression {
    return buildInvocationLikeIrInternal(
        boundArgumentExprs.map { it.prepareAsArgument() },
        { args, _ -> buildActualCall(args) },
        buildResultCleanup,
    )
}

/**
 * Contains logic for invocation-like IR. Used for actual invocations, but also e.g. for [BoundArrayLiteralExpression].
 * Doesn't assume any value for [BoundExpression.isEvaluationResultReferenceCounted]; refcounting logic can be cleanly
 * customized with [buildResultCleanup].
 *
 * @param assumeNothrow if true, [buildActualCall] will not receive a landingpad
 */
internal fun buildGenericInvocationLikeIr(
    context: ExecutionScopedCTContext,
    invocationLocation: Span,
    boundArgumentExprs: List<BoundExpression<*>>,
    buildActualCall: (arguments: List<IrTemporaryValueReference>, landingpad: IrInvocationExpression.Landingpad?) -> IrExpression,
    buildResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable> = { emptyList() },
    assumeNothrow: Boolean,
): IrImplicitEvaluationExpression {
    return buildGenericInvocationLikeIrWithPreparedArguments(
        context,
        invocationLocation,
        boundArgumentExprs.prepareAsArguments(context),
        buildActualCall,
        buildResultCleanup,
        assumeNothrow,
    )
}

/**
 * Like [buildGenericInvocationLikeIr], but the arguments have been [prepareAsArgument]ed by the caller.
 */
private fun buildGenericInvocationLikeIrWithPreparedArguments(
    context: ExecutionScopedCTContext,
    invocationLocation: Span,
    arguments: List<PreparedInvocationArgument>,
    buildActualCall: (arguments: List<IrTemporaryValueReference>, landingpad: IrInvocationExpression.Landingpad?) -> IrExpression,
    buildResultCleanup: (IrTemporaryValueReference) -> List<IrExecutable>,
    assumeNothrow: Boolean,
): IrImplicitEvaluationExpression {
    return buildInvocationLikeIrInternal(
        arguments,
        { args, argsCleanupCode ->
            val landingpad = if (assumeNothrow) null else {
                val cleanupCode = argsCleanupCode + context.getExceptionHandlingLocalDeferredCode().mapToBackendIrWithDebugLocations()
                val landingpadContext = MutableExecutionScopedCTContext.deriveFrom(context)
                val throwableVar = VariableDeclaration(
                    invocationLocation,
                    AstAnnotationSet.EMPTY,
                    null,
                    null,
                    null,
                    IdentifierToken(
                        landingpadContext.findInternalVariableName("t"),
                        invocationLocation
                    ),
                    NamedTypeReference(IdentifierToken(context.swCtx.throwable.simpleName, invocationLocation)),
                    null,
                ).bindTo(landingpadContext)
                throwableVar.semanticAnalysisPhase1(Diagnosis.failOnError())
                throwableVar.semanticAnalysisPhase2(Diagnosis.failOnError())
                throwableVar.semanticAnalysisPhase3(Diagnosis.failOnError())
                landingpadContext.addVariable(throwableVar)

                val exceptionTemporary = IrCreateTemporaryValueImpl(
                    IrVariableAccessExpressionImpl(throwableVar.backendIrDeclaration)
                )
                val rethrowStmt = IrCodeChunkImpl(
                    // also when an Error passes by the catch, the scopes around the try have to be cleaned up
                    context.getDeferredCodeForUncatchableThrow().mapToBackendIrWithDebugLocations()
                    +
                    listOf(IrThrowStatementImpl(IrTemporaryValueReferenceImpl(exceptionTemporary), ignoreLocalCatchBlock = true))
                )
                val catchOrRethrow: List<IrExecutable> = if (context.isInTryContext) {
                    val isError = IrCreateTemporaryValueImpl(buildInstanceOf(
                        landingpadContext.swCtx,
                        IrTemporaryValueReferenceImpl(exceptionTemporary),
                        landingpadContext.swCtx.error.getBoundReferenceAssertNoTypeParameters(),
                        null,
                    ))

                    val catchOrThrowBranch = IrConditionalBranchImpl(
                        condition = IrTemporaryValueReferenceImpl(isError),
                        thenBranch = rethrowStmt,
                        elseBranch = IrCatchExceptionStatementImpl(IrTemporaryValueReferenceImpl(exceptionTemporary)),
                    )

                    listOf(isError, catchOrThrowBranch)
                } else {
                    listOf(rethrowStmt)
                }

                IrInvocationExpression.Landingpad(
                    throwableVar.backendIrDeclaration,
                    IrCodeChunkImpl(cleanupCode + exceptionTemporary + catchOrRethrow),
                )
            }

            buildActualCall(args, landingpad)
        },
        buildResultCleanup,
    )
}

private class IrCatchExceptionStatementImpl(
    override val exceptionReference: IrTemporaryValueReference
) : IrCatchExceptionStatement