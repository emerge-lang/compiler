package compiler.binding

import compiler.ast.type.SlotOwnership
import compiler.ast.AssignmentStatement
import compiler.ast.AstFunctionAttribute
import compiler.ast.VariableOwnership
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.MemberAccessExpression
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.SingleBranchJoinExecutionScopedCTContext
import compiler.binding.context.holdingTemporaries
import compiler.binding.context.effect.PartialObjectInitialization
import compiler.binding.context.effect.VariableInitialization
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.expression.*
import compiler.binding.expression.BoundExpression.Companion.tryAsVariable
import compiler.binding.impurity.Impurity
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.impurity.ReassignmentBeyondBoundary
import compiler.binding.misc_ir.*
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.instantiateAllParametersForWriting
import compiler.diagnostic.*
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import io.github.tmarsteel.emerge.backend.api.ir.*

class BoundObjectMemberAssignmentStatement(
    private val contextBeforeTargetObject: ExecutionScopedCTContext,
    context: ExecutionScopedCTContext,
    declaration: AssignmentStatement<MemberAccessExpression>,
    val targetObjectExpression: BoundExpression<*>,
    /** non-null iff the member is accessed with the null-safe operator `?.` */
    val nullSafeAccess: BoundInvocationExpression.NullSafeAccess?,
    val memberName: String,
    val considerSetters: Boolean,
    toAssignExpression: BoundExpression<*>,
) : BoundAssignmentStatement<MemberAccessExpression>(context, declaration, toAssignExpression) {
    private var physicalMembers: Set<BoundBaseTypeMemberVariable> = emptySet()
    private var setterInvocation: BoundInvocationExpression = InvocationExpression(
        declaration.targetExpression,
        null,
        listOf(declaration.valueExpression),
        declaration.span,
    ).bindTo(
        contextBeforeTargetObject,
        SetterFilter(),
        SetterDisambiguationBehavior,
        boundReceiver = targetObjectExpression,
        nullSafeAccess = nullSafeAccess,
        boundArguments = listOf(toAssignExpression),
        operandUsagesAppliedByCaller = true,
    )

    // the setter invocation is evaluated after toAssignExpression, which is derived from targetObjectExpression; what
    // calling the setter does is tracked there
    private val _modifiedContext = MutableExecutionScopedCTContext.deriveFrom(setterInvocation.modifiedContext)

    /** for [nullSafeAccess]: where the target object evaluated to null, so neither the value is evaluated nor the assignment happens */
    private val contextWhenTargetObjectNull = nullSafeAccess?.let { MutableExecutionScopedCTContext.deriveFrom(targetObjectExpression.modifiedContext) }

    override val modifiedContext: ExecutionScopedCTContext = if (nullSafeAccess == null) _modifiedContext else SingleBranchJoinExecutionScopedCTContext(
        targetObjectExpression.modifiedContext,
        _modifiedContext,
        contextWhenTargetObjectNull!!,
    )

    /**
     * Whether the assignment is skipped if the target object evaluates to `null`. True iff the member is accessed
     * with `?.` on a target object of a nullable type.
     */
    private val skipsAssignmentOnNullTargetObject: Boolean
        get() = nullSafeAccess != null && targetObjectExpression.type?.isNullable == true

    override fun additionalSemanticAnalysisPhase1(diagnosis: Diagnosis) {
        targetObjectExpression.semanticAnalysisPhase1(diagnosis)
        if (considerSetters) {
            setterInvocation.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun assignmentTargetSemanticAnalysisPhase2(diagnosis: Diagnosis) {
        targetObjectExpression.semanticAnalysisPhase2(diagnosis)
        val baseType = targetObjectExpression.type ?: return
        if (baseType.isNullable && nullSafeAccess == null) {
            diagnosis.unsafeObjectTraversal(targetObjectExpression, declaration.targetExpression.accessOperatorToken)
        } else if (!baseType.isNullable && nullSafeAccess != null) {
            diagnosis.superfluousSafeObjectTraversal(targetObjectExpression, declaration.targetExpression.accessOperatorToken)
        }
        if (nullSafeAccess != null) {
            val targetObjectImplications = targetObjectExpression.implications
            VariableTypeRefinement.trackImplications(targetObjectImplications, BoundExpression.ImplyingResult.NON_NULL_VALUE, nullSafeAccess.contextWhenReceiverNotNull)
            VariableTypeRefinement.trackImplications(targetObjectImplications, BoundExpression.ImplyingResult.NULL_VALUE, contextWhenTargetObjectNull!!)
        }

        physicalMembers = baseType.findMemberVariable(memberName)
        physicalMembers.forEach { it.semanticAnalysisPhase2(diagnosis) }
        if (physicalMembers.isNotEmpty()) {
            // this class verifies the initialization of the member itself
            (targetObjectExpression as? BoundIdentifierExpression)?.allowPartiallyUninitializedValue()
            targetObjectExpression.setEvaluationResultUsage(TransientValueUsage(declaration.span))
        } else if (considerSetters) {
            // the setter decides the expected type of the value, so it has to be chosen before the value is analysed
            setterSemanticAnalysisPhase2(diagnosis)
        }
    }

    override val expectedTypeOfAssignedValue: BoundTypeReference? get() = if (setterAnalysed) null else assignmentTargetType

    override val assignmentTargetType: BoundTypeReference? get() {
        val contextualType = if (physicalMembers.isNotEmpty() || !considerSetters) {
            physicalMembers.firstOrNull()?.type
        } else {
            setterInvocation.functionToInvoke?.parameterTypes?.getOrNull(1)
        }

        val targetObjectTypeBindings = targetObjectExpression.type?.inherentTypeBindings
            ?: return null

        val instantiated = contextualType?.instantiateAllParametersForWriting(targetObjectTypeBindings)
        if (physicalMembers.any { it.isDecorated } && !isInitializationByConstructor) {
            // a decorated value is of the mutability of the object, see BoundClassConstructor.returnType
            val objectMutability = targetObjectExpression.type?.mutability?.let { if (it == TypeMutability.OWN) TypeMutability.MUTABLE else it }
            return instantiated?.withMutability(objectMutability)
        }
        return instantiated
    }

    // the constructor takes the decorated values with the mutability of the object it makes
    private val isInitializationByConstructor: Boolean get() =
        ((targetObjectExpression as? BoundIdentifierExpression)?.referral as? BoundIdentifierExpression.ReferringVariable)?.variable?.isSelfOfConstructor == true

    override val assignedValueUsage: ValueUsage get() = setterInvocation.argumentUsages.singleOrNull()?.takeIf { physicalMembers.isEmpty() } ?: CreateReferenceValueUsage(
        assignmentTargetType,
        declaration.targetExpression.memberName.span,
        VariableOwnership.CAPTURED,
        capturesIntoIsolatedGraph = storesIntoOwnObject,
    )

    /** whether the value is stored in an `own` object, so it has to be isolated; see [BoundExpression.borrowsFrom] */
    private val storesIntoOwnObject: Boolean get() = physicalMembers.isNotEmpty()
        && physicalMembers.none { it.ownership == SlotOwnership.REF }
        && assignmentTargetType?.isReferredInSlot != true
        && targetObjectExpression.borrowsFrom.isNotEmpty()
        && targetObjectExpression.type?.holdsOnlyConst() != true

    override fun setTargetNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        targetObjectExpression.setNothrow(boundary)
        setterInvocation.setNothrow(boundary)
    }

    private var setterAnalysed = false

    private fun setterSemanticAnalysisPhase2(diagnosis: Diagnosis) {
        setterAnalysed = true
        run {
            val availableSetters = mutableSetOf<BoundFunction>()
            var isSetterMissingAttribute = false
            diagnosis.doWithTransformedFindings(setterInvocation::semanticAnalysisPhase2) { findings ->
                findings.mapNotNull { finding ->
                    if (finding is SuperfluousSafeObjectTraversal) {
                        // already reported by this class
                        return@mapNotNull null
                    }

                    if (finding is AmbiguousInvocationDiagnostic && finding.invocation === setterInvocation.declaration) {
                        availableSetters.addAll(finding.candidates)
                        return@mapNotNull null
                    }

                    if (finding is UnresolvableFunctionOverloadDiagnostic && finding.functionNameReference.span == declaration.targetExpression.memberName.span) {
                        availableSetters.clear()
                        return@mapNotNull null
                    }

                    if (finding is FunctionMissingAttributeDiagnostic && finding.span == declaration.span) {
                        isSetterMissingAttribute = true
                    }

                    return@mapNotNull if (physicalMembers.isEmpty()) {
                        finding
                    } else {
                        null
                    }
                }
            }
            setterInvocation.functionToInvoke?.let(availableSetters::add)
            if (physicalMembers.isEmpty()) {
                // the usage of the value is set by the superclass
                setterInvocation.receiverUsage?.let(targetObjectExpression::setEvaluationResultUsage)
            }

            if (availableSetters.size + physicalMembers.size > 1) {
                diagnosis.ambiguousMemberVariableWrite(this, physicalMembers, availableSetters)
            }

            if (availableSetters.size + physicalMembers.size == 0 && !isSetterMissingAttribute) {
                when (probeGetter(diagnosis)) {
                    GetterProbeResult.ONE_CANDIDATE -> {
                        diagnosis.illegalAssignment("Member variable $memberName is read-only", this@BoundObjectMemberAssignmentStatement)
                    }
                    GetterProbeResult.NO_CANDIDATE -> {
                        diagnosis.unresolvableMemberVariable(declaration.targetExpression, targetObjectExpression.type)
                    }
                    GetterProbeResult.RESOLUTION_FAILURE -> Unit
                }
            }
        }
    }

    override fun assignedExpressionReplaced(original: BoundExpression<*>, replacement: BoundExpression<*>) {
        setterInvocation.replaceArgument(original, replacement)
    }

    private enum class GetterProbeResult {
        NO_CANDIDATE,
        ONE_CANDIDATE,
        RESOLUTION_FAILURE,
    }

    private fun probeGetter(diagnosis: Diagnosis): GetterProbeResult {
        val getterInvocation = InvocationExpression(
            declaration.targetExpression,
            null,
            emptyList(),
            declaration.span,
        ).bindTo(
            contextBeforeTargetObject,
            GetterFilter(),
            boundReceiver = targetObjectExpression,
            boundArguments = emptyList(),
            operandUsagesAppliedByCaller = true,
            dispatchOnNonNullReceiver = true,
            receiverAlreadyAnalysed = true,
        )

        var result = GetterProbeResult.NO_CANDIDATE
        diagnosis.doWithTransformedFindings(
            action = { probeDiagnosis ->
                getterInvocation.semanticAnalysisPhase1(probeDiagnosis)
                getterInvocation.semanticAnalysisPhase2(probeDiagnosis)
            },
            transformer = { findings ->
                val probeFindings = findings.toList()
                val errors = probeFindings.filter { it.severity >= Diagnostic.Severity.ERROR }

                fun isNoCandidateFinding(finding: Diagnostic): Boolean {
                    return finding is UnresolvableFunctionOverloadDiagnostic
                        && finding.functionNameReference.span == declaration.targetExpression.memberName.span
                        && !finding.functionDeclaredAtAll
                }

                fun isIncompatibleCandidateFinding(finding: Diagnostic): Boolean {
                    if (finding is ValueNotAssignableDiagnostic) {
                        return true
                    }
                    return finding is UnresolvableFunctionOverloadDiagnostic
                        && finding.functionNameReference.span == declaration.targetExpression.memberName.span
                        && finding.functionDeclaredAtAll
                        && finding.inapplicableCandidates.isEmpty()
                }

                val isAmbiguous = probeFindings.any {
                    it is AmbiguousInvocationDiagnostic && it.invocation === getterInvocation.declaration
                }
                val chosenOverloadIsLegal = getterInvocation.chosenOverloadIsLegal
                result = when {
                    isAmbiguous -> GetterProbeResult.RESOLUTION_FAILURE
                    chosenOverloadIsLegal == true && errors.isEmpty() -> GetterProbeResult.ONE_CANDIDATE
                    chosenOverloadIsLegal == false
                        && !getterInvocation.chosenOverloadReceiverMentionsTypeVariables
                        && getterInvocation.chosenOverloadHasMismatchingReceiverBaseType
                        && errors.all(::isIncompatibleCandidateFinding) -> GetterProbeResult.NO_CANDIDATE
                    chosenOverloadIsLegal == null && errors.isEmpty() -> GetterProbeResult.NO_CANDIDATE
                    chosenOverloadIsLegal == null && errors.all(::isNoCandidateFinding) -> GetterProbeResult.NO_CANDIDATE
                    else -> GetterProbeResult.RESOLUTION_FAILURE
                }

                if (result == GetterProbeResult.RESOLUTION_FAILURE) {
                    probeFindings.asSequence().filter {
                        it.severity >= Diagnostic.Severity.ERROR
                            && it !is SuperfluousSafeObjectTraversal
                            && !isNoCandidateFinding(it)
                    }
                } else {
                    emptySequence()
                }
            },
        )
        if (result == GetterProbeResult.ONE_CANDIDATE) {
            getterInvocation.functionToInvoke!!.validateAccessFrom(declaration.targetExpression.memberName.span, diagnosis)
        }
        return result
    }

    override fun additionalSemanticAnalysisPhase2(diagnosis: Diagnosis) {
        if (storesIntoOwnObject && !isIsolatedValue(toAssignExpression, assignedValueUsage) && !toAssignExpression.isAutocopyNeeded(assignedValueUsage)) {
            diagnosis.add(ValueNotIsolatedDiagnostic(
                ValueNotIsolatedDiagnostic.Reason.StoredInOwnObject,
                toAssignExpression.declaration.span,
                toAssignExpression.notIsolatedBecause,
            ))
        }

        if (considerSetters && !setterAnalysed) {
            // the value has been analysed already, its expected type is that of the physical member
            setterInvocation.setsExpectedTypesOfArguments = false
            setterSemanticAnalysisPhase2(diagnosis)
        }

        physicalMembers.singleOrNull()?.let { member ->
            val memberOwnerVariable = targetObjectExpression.tryAsVariable()
            if (memberOwnerVariable == null && !member.isReAssignable) {
                // only objects in a variable can be partially initialized (self in a constructor); any other object
                // was fully initialized by its constructor
                diagnosis.illegalAssignment("Member variable ${member.name} is already initialized, cannot re-assign", this@BoundObjectMemberAssignmentStatement)
            }
            memberOwnerVariable?.let { memberOwnerVariable ->
                val repetitionRelativeToMemberHolder = context.getRepetitionBehaviorRelativeTo(memberOwnerVariable.modifiedContext)

                initializationStateBefore = context.getEphemeralState(PartialObjectInitialization, memberOwnerVariable).getMemberInitializationState(member)
                if (initializationStateBefore == VariableInitialization.State.NOT_INITIALIZED || initializationStateBefore == VariableInitialization.State.MAYBE_INITIALIZED) {
                    _modifiedContext.trackSideEffect(
                        PartialObjectInitialization.Effect.WriteToMemberVariableEffect(memberOwnerVariable, member)
                    )
                }
                if (initializationStateBefore == VariableInitialization.State.MAYBE_INITIALIZED || repetitionRelativeToMemberHolder.mayRepeat) {
                    if (member.isReAssignable) {
                        _modifiedContext.trackSideEffect(PartialObjectInitialization.Effect.WriteToMemberVariableEffect(memberOwnerVariable, member))
                    } else {
                        diagnosis.illegalAssignment("Member variable ${member.name} may already have been initialized, cannot assign a value again", this@BoundObjectMemberAssignmentStatement)
                    }
                }
                if (initializationStateBefore == VariableInitialization.State.INITIALIZED) {
                    if (!member.isReAssignable) {
                        diagnosis.illegalAssignment("Member variable ${member.name} is already initialized, cannot re-assign", this@BoundObjectMemberAssignmentStatement)
                    }
                }
            }

            member.validateAccessFrom(declaration.span, diagnosis)
        }
    }

    private var initializationStateBefore: VariableInitialization.State? = null

    override fun assignmentTargetSemanticAnalysisPhase3(diagnosis: Diagnosis) {
        targetObjectExpression.semanticAnalysisPhase3(diagnosis)
    }

    override fun additionalSemanticAnalysisPhase3(diagnosis: Diagnosis) {

        targetObjectExpression.type?.let { memberOwnerType ->
            if (initializationStateBefore != VariableInitialization.State.NOT_INITIALIZED && !memberOwnerType.mutability.isMutable) {
                diagnosis.valueNotAssignable(
                    memberOwnerType.withMutability(TypeMutability.MUTABLE),
                    memberOwnerType,
                    "Cannot mutate a value of type $memberOwnerType",
                    targetObjectExpression.declaration.span,
                )
            }
        }

        if (physicalMembers.isEmpty() && considerSetters) {
            setterInvocation.semanticAnalysisPhase3(diagnosis)
        }
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        super.visitReadsBeyond(boundary, visitor)
        targetObjectExpression.visitReadsBeyond(boundary, visitor)
        // the member access can't possibly read more than the targetObjectExpression already does
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        super.visitWritesBeyond(boundary, visitor)
        targetObjectExpression.visitWritesBeyond(boundary, visitor)
        var targetReadsBeyondBoundary = false
        targetObjectExpression.visitReadsBeyond(boundary) { impurity ->
            if (impurity.kind == Impurity.ActionKind.READ) {
                targetReadsBeyondBoundary = true
            }
        }
        if (targetReadsBeyondBoundary) {
            // TODO: does this need more detail? information from the reading impurity is dropped
            visitor.visit(ReassignmentBeyondBoundary.MemberVariable(memberName, targetObjectExpression.declaration.span .. declaration.valueExpression.span))
        }
    }

    private inner class GetterFilter : BoundInvocationExpression.CandidateFilter {
        override fun inspect(candidate: BoundFunction): BoundInvocationExpression.CandidateFilter.Result {
            return if (candidate.attributes.firstAccessorAttribute?.kind == AccessorKind.Read) {
                BoundInvocationExpression.CandidateFilter.Result.Applicable
            } else {
                BoundInvocationExpression.CandidateFilter.Result.Inapplicable(FunctionMissingAttributeDiagnostic(
                    candidate,
                    this@BoundObjectMemberAssignmentStatement.declaration.span,
                    AstFunctionAttribute.Accessor(AccessorKind.Read, KeywordToken(Keyword.GET)),
                    reason = null,
                ))
            }
        }
    }

    private inner class SetterFilter : BoundInvocationExpression.CandidateFilter {
        override fun inspect(candidate: BoundFunction): BoundInvocationExpression.CandidateFilter.Result {
            return if (candidate.attributes.firstAccessorAttribute?.kind == AccessorKind.Write) {
                BoundInvocationExpression.CandidateFilter.Result.Applicable
            } else {
                BoundInvocationExpression.CandidateFilter.Result.Inapplicable(FunctionMissingAttributeDiagnostic(
                    candidate,
                    this@BoundObjectMemberAssignmentStatement.declaration.span,
                    AstFunctionAttribute.Accessor(AccessorKind.Write, KeywordToken(Keyword.SET)),
                    reason = null,
                ))
            }
        }
    }

    override fun toBackendIrStatement(): IrExecutable {
        val member = physicalMembers.firstOrNull() ?: return setterInvocation.toBackendIrStatement()

        val baseTemporary = IrCreateTemporaryValueImpl(targetObjectExpression.toBackendIrExpression())
        // for ?., the code using this reference only runs if the base is not null
        val baseReference = IrTemporaryValueReferenceImpl(
            baseTemporary,
            targetObjectExpression.type!!.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE).toBackendIr(),
        )

        val dropPreviousReferenceCode: IrCodeChunk?
        if (initializationStateBefore == VariableInitialization.State.NOT_INITIALIZED) {
            // this is the first assignment, no need to drop a previous reference
            dropPreviousReferenceCode = null
        } else {
            var previousType = member.type!!.toBackendIr()
            if (initializationStateBefore == VariableInitialization.State.MAYBE_INITIALIZED) {
                // forces a null-check on the reference drop, which prevents a nullpointer deref for an empty object
                previousType = previousType.asNullable()
            }
            val previousTemporary = IrCreateTemporaryValueImpl(
                IrClassFieldAccessExpressionImpl(
                    baseReference,
                    member.field.toBackendIr(),
                    previousType,
                ),
            )
            dropPreviousReferenceCode = IrCodeChunkImpl(listOf(
                previousTemporary,
                IrDropStrongReferenceStatementImpl(previousTemporary),
            ))
        }

        val baseTemporaryRefIncrement = IrCreateStrongReferenceStatementImpl(baseTemporary)
            .takeUnless { targetObjectExpression.isEvaluationResultReferenceCounted }
            .takeUnless { targetObjectExpression.isEvaluationResultAnchored }
        val baseRelease = IrDropStrongReferenceStatementImpl(baseTemporary)
            .takeUnless { targetObjectExpression.isEvaluationResultAnchored }
        val toAssignTemporary = contextBeforeTargetObject.holdingTemporaries { temporaries ->
            temporaries.hold(targetObjectExpression.declaration.span, listOfNotNull(baseRelease))
            IrCreateTemporaryValueImpl(toAssignExpression.toBackendIrExpression())
        }
        val toAssignRefIncrement = IrCreateStrongReferenceStatementImpl(toAssignTemporary)
            .takeUnless { toAssignExpression.isEvaluationResultReferenceCounted }

        val assign = IrCodeChunkImpl(listOfNotNull(
            toAssignTemporary,
            toAssignRefIncrement,
            dropPreviousReferenceCode,
            IrAssignmentStatementImpl(
                IrAssignmentStatementTargetClassFieldImpl(
                    member.field.toBackendIr(),
                    baseReference,
                ),
                IrTemporaryValueReferenceImpl(toAssignTemporary),
            ),
        ))

        val assignIfBaseNotNull: IrExecutable = if (!skipsAssignmentOnNullTargetObject) assign else {
            val baseIsNull = IrCreateTemporaryValueImpl(IrIsNullExpressionImpl(IrTemporaryValueReferenceImpl(baseTemporary), context.swCtx))
            IrCodeChunkImpl(listOf(
                baseIsNull,
                IrConditionalBranchImpl(
                    IrTemporaryValueReferenceImpl(baseIsNull),
                    IrCodeChunkImpl(emptyList()),
                    assign,
                ),
            ))
        }

        return IrCodeChunkImpl(listOfNotNull(
            baseTemporary,
            baseTemporaryRefIncrement,
            assignIfBaseNotNull,
            // the type of the base temporary is nullable, so this is null-safe
            baseRelease,
        ))
    }
}

internal class IrAssignmentStatementTargetClassFieldImpl(
    override val field: IrClass.Field,
    override val objectValue: IrTemporaryValueReference,
) : IrAssignmentStatement.Target.ClassField