package compiler.binding

import compiler.ast.AssignmentStatement
import compiler.ast.Expression
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.ValueUsage
import compiler.binding.expression.applyEvaluationResultUsage
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrAssignmentStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference

abstract class BoundAssignmentStatement<AstTarget : Expression>(
    override val context: ExecutionScopedCTContext,
    override val declaration: AssignmentStatement<AstTarget>,
    toAssignExpression: BoundExpression<*>
) : BoundStatement<AssignmentStatement<AstTarget>> {
    var toAssignExpression = toAssignExpression
        private set

    private val seanHelper = SeanHelper()

    final override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            toAssignExpression.semanticAnalysisPhase1(diagnosis)
            additionalSemanticAnalysisPhase1(diagnosis)
        }
    }

    protected abstract fun additionalSemanticAnalysisPhase1(diagnosis: Diagnosis)

    /**
     * does [SemanticallyAnalyzable.semanticAnalysisPhase2] only on the target of the assignment
     * with the goal of making [assignmentTargetType] available.
     */
    protected abstract fun assignmentTargetSemanticAnalysisPhase2(diagnosis: Diagnosis)

    /**
     * the type of the assignment target; if available, must be set after [assignmentTargetSemanticAnalysisPhase2]
     */
    protected abstract val assignmentTargetType: BoundTypeReference?
    protected abstract val assignedValueUsage: ValueUsage

    /** the type to [BoundExpression.setExpectedEvaluationResultType] on the value, after [assignmentTargetSemanticAnalysisPhase2] */
    protected open val expectedTypeOfAssignedValue: BoundTypeReference? get() = assignmentTargetType

    abstract fun additionalSemanticAnalysisPhase2(diagnosis: Diagnosis)

    /** Called when applying the assigned value usage replaces the right-hand side with an effective expression. */
    protected open fun assignedExpressionReplaced(original: BoundExpression<*>, replacement: BoundExpression<*>) {}

    final override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            toAssignExpression.markEvaluationResultUsed()

            assignmentTargetSemanticAnalysisPhase2(diagnosis)
            expectedTypeOfAssignedValue?.let { targetType ->
                toAssignExpression.setExpectedEvaluationResultType(targetType, diagnosis)
            }

            toAssignExpression.semanticAnalysisPhase2(diagnosis)
            additionalSemanticAnalysisPhase2(diagnosis)
            val originalExpression = toAssignExpression
            val effectiveExpression = originalExpression.applyEvaluationResultUsage(assignedValueUsage, diagnosis)
            toAssignExpression = effectiveExpression
            if (effectiveExpression !== originalExpression) {
                assignedExpressionReplaced(originalExpression, effectiveExpression)
            }

            toAssignExpression.type?.also { assignedType ->
                assignmentTargetType?.also { targetType ->
                    assignedType.evaluateAssignabilityTo(targetType, toAssignExpression.declaration.span)
                        ?.let(diagnosis::add)
                }
            }
        }
    }

    protected abstract fun setTargetNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary)

    protected var nothrowBoundary: NothrowViolationDiagnostic.SideEffectBoundary? = null
        private set
    final override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        seanHelper.requirePhase3NotDone()
        require(nothrowBoundary == null) { "setNothrow called more than once" }

        this.nothrowBoundary = boundary
        toAssignExpression.setNothrow(boundary)
        setTargetNothrow(boundary)
    }

    final override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            assignmentTargetSemanticAnalysisPhase3(diagnosis)
            toAssignExpression.semanticAnalysisPhase3(diagnosis)
            additionalSemanticAnalysisPhase3(diagnosis)
        }
    }

    /** for the parts of the target that are evaluated before the value; their effects precede those of the value */
    protected open fun assignmentTargetSemanticAnalysisPhase3(diagnosis: Diagnosis) {}

    protected abstract fun additionalSemanticAnalysisPhase3(diagnosis: Diagnosis)

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        toAssignExpression.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        toAssignExpression.visitWritesBeyond(boundary, visitor)
    }
}

/**
 * [BoundAssignmentStatement] is a [BoundExpression] because the compiler wants to detect accidental use of `=` instead
 * of `==`. So [BoundAssignmentStatement.toBackendIrStatement] must return an [IrExpression], as per the [BoundExpression]
 * contract. Consequently, this class must also implement [IrExpression] even though it's not. Unavoidable.
 */
internal class IrAssignmentStatementImpl(
    override val target: IrAssignmentStatement.Target,
    override val value: IrTemporaryValueReference,
) : IrAssignmentStatement