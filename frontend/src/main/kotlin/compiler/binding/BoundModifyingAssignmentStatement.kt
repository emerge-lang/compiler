package compiler.binding

import compiler.ast.ModifyingAssignmentStatement
import compiler.ast.expression.AstAnalysedExpression
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.SingleBranchJoinExecutionScopedCTContext
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.context.holdingTemporaries
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundInvocationExpression
import compiler.binding.expression.BoundSharedValueExpression
import compiler.binding.expression.IrConditionalBranchImpl
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.IrIsNullExpressionImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.diagnostic.FunctionMissingAttributeDiagnostic.Companion.requireOperatorAttribute
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.OperatorNotDeclaredDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic
import compiler.diagnostic.superfluousSafeObjectTraversal
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable

/**
 * The function chosen for [operation] decides what this does: if it changes the target itself, [operation] is all there
 * is. Otherwise, its result is assigned to the target by [assignment].
 */
class BoundModifyingAssignmentStatement(
    override val context: ExecutionScopedCTContext,
    override val declaration: ModifyingAssignmentStatement,
    /** the object that the target is a part of, is evaluated first */
    private val holder: BoundSharedValueExpression?,
    /** non-null iff the target is a member accessed with `?.`; then there also is a [holder] */
    private val nullSafeAccess: BoundInvocationExpression.NullSafeAccess?,
    /** the receiver of [operation] */
    private val currentValue: BoundExpression<*>,
    private val operation: BoundInvocationExpression,
    /** the result of [operation], as used in [assignment] */
    private val newValue: AstAnalysedExpression,
    private val assignment: BoundStatement<*>,
    /** whether the [assignment] refers to the [sharedIndices] before it evaluates [newValue] */
    private val evaluatesNewValueBeforeAssignment: Boolean,
    /** evaluated as a part of [currentValue] */
    private val sharedIndices: List<BoundSharedValueExpression>,
) : BoundStatement<ModifyingAssignmentStatement> {
    private val seanHelper = SeanHelper()

    private val contextWhenHolderNull = nullSafeAccess?.let { MutableExecutionScopedCTContext.deriveFrom(holder!!.modifiedContext) }

    // if there is no assignment, that is not analysed and doesn't have any effects
    override val modifiedContext: ExecutionScopedCTContext = if (nullSafeAccess == null) assignment.modifiedContext else SingleBranchJoinExecutionScopedCTContext(
        holder!!.modifiedContext,
        assignment.modifiedContext,
        contextWhenHolderNull!!,
    )

    private var assigns = false

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = seanHelper.phase1(diagnosis) {
        val nErrorsBefore = diagnosis.nErrors
        holder?.semanticAnalysisPhase1(diagnosis)
        holder?.markEvaluationResultUsed()
        operation.semanticAnalysisPhase1(diagnosis)
        if (diagnosis.nErrors == nErrorsBefore) {
            // otherwise, what is wrong with the target would be reported again
            assignment.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = seanHelper.phase2(diagnosis) {
        val nErrorsBefore = diagnosis.nErrors
        holder?.semanticAnalysisPhase2(diagnosis)
        if (nullSafeAccess != null) {
            if (holder!!.type?.isNullable == false) {
                diagnosis.superfluousSafeObjectTraversal(holder, nullSafeAccess.accessOperatorToken)
            }
            VariableTypeRefinement.trackImplications(holder.implications, BoundExpression.ImplyingResult.NON_NULL_VALUE, nullSafeAccess.contextWhenReceiverNotNull)
            VariableTypeRefinement.trackImplications(holder.implications, BoundExpression.ImplyingResult.NULL_VALUE, contextWhenHolderNull!!)
        }

        diagnosis.doWithTransformedFindings(operation::semanticAnalysisPhase2) { findings ->
            findings.map { finding ->
                if (finding is UnresolvableFunctionOverloadDiagnostic && finding.functionNameReference == operation.functionNameToken) {
                    operatorNotDeclared(finding)
                } else {
                    finding
                }
            }
        }
        requireOperatorAttribute(operation, this, diagnosis)

        assigns = !seanHelper.phase1HadErrors
            && diagnosis.nErrors == nErrorsBefore
            && operation.functionToInvoke != null
            && !operation.isPreferredFunctionChosen
        if (assigns) {
            assignment.semanticAnalysisPhase2(diagnosis)
        }

        holder?.applyUsages(diagnosis)
        sharedIndices.forEach { it.applyUsages(diagnosis) }
    }

    private fun operatorNotDeclared(finding: UnresolvableFunctionOverloadDiagnostic): OperatorNotDeclaredDiagnostic {
        val functions = declaration.functions
        val inPlaceHint = if (ModifyingAssignmentStatement.isFreshObject(currentValue)) {
            "function ${functions.regular}; ${functions.inPlace} cannot be used because reading the target gives a new object, changes to it would be lost"
        } else {
            "functions ${functions.inPlace} and ${functions.regular}"
        }
        return OperatorNotDeclaredDiagnostic(
            "Operator ${declaration.operatorToken.operator.text} ($inPlaceHint) not declared for type ${finding.receiverType ?: "<unknown>"}",
            operation.declaration,
        )
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        seanHelper.requirePhase3NotDone()
        holder?.setNothrow(boundary)
        // includes the operation
        assignment.setNothrow(boundary)
    }

    /** includes the [operation] */
    private val executedStatement: BoundStatement<*> get() = if (assigns) assignment else operation

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = seanHelper.phase3(diagnosis) {
        holder?.semanticAnalysisPhase3(diagnosis)
        executedStatement.semanticAnalysisPhase3(diagnosis)
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        holder?.visitReadsBeyond(boundary, visitor)
        executedStatement.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        holder?.visitWritesBeyond(boundary, visitor)
        executedStatement.visitWritesBeyond(boundary, visitor)
    }

    override fun toBackendIrStatement(): IrExecutable = context.holdingTemporaries { temporaries ->
        holder?.statementTemporaries = temporaries
        sharedIndices.forEach { it.statementTemporaries = temporaries }

        val code = ArrayList<IrExecutable>()
        holder?.let { code.add(it.toBackendIrStatement()) }

        val modification = buildModificationIr()
        if (nullSafeAccess != null && holder!!.type!!.isNullable) {
            val holderIsNull = IrCreateTemporaryValueImpl(IrIsNullExpressionImpl(IrTemporaryValueReferenceImpl(holder.evaluatedTemporary), context.swCtx))
            code.add(holderIsNull)
            code.add(IrConditionalBranchImpl(
                IrTemporaryValueReferenceImpl(holderIsNull),
                IrCodeChunkImpl(emptyList()),
                modification,
            ))
        } else {
            code.add(modification)
        }

        holder?.let { code.addAll(it.releaseCode) }
        IrCodeChunkImpl(code)
    }

    private fun buildModificationIr(): IrExecutable {
        val code = ArrayList<IrExecutable>()
        if (assigns && evaluatesNewValueBeforeAssignment) {
            newValue.evaluatedTemporary = IrCreateTemporaryValueImpl(operation.toBackendIrExpression()).also(code::add)
        }
        code.add(executedStatement.toBackendIrStatement())
        sharedIndices.forEach { code.addAll(it.releaseCode) }
        return IrCodeChunkImpl(code)
    }
}
