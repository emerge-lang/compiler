package compiler.binding.expression

import compiler.binding.misc_ir.mayNeedConversionTo
import compiler.binding.BoundVariable
import compiler.ast.expression.AstTryCatchExpression
import compiler.binding.BoundCodeChunk
import compiler.binding.SeanHelper
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MultiBranchJoinExecutionScopedCTContext
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.context.effect.SingletonEphemeralStateClass.Companion.getEphemeralState
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrTryCatchExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration

class BoundTryCatchExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstTryCatchExpression,
    val fallibleCode: BoundCodeChunk,
    val catchBlock: BoundCatchBlockExpression,
) : BoundExpression<AstTryCatchExpression> {
    override val modifiedContext = MultiBranchJoinExecutionScopedCTContext(
        context,
        listOf(fallibleCode.modifiedContext, catchBlock.modifiedContext)
    )

    /** see [mayNeedConversionTo] */
    private val convertsResult: Boolean get() {
        val resultType = type ?: return false
        return listOfNotNull(fallibleCode.type, catchBlock.type).any { it.mayNeedConversionTo(resultType) }
    }

    override val isEvaluationResultReferenceCounted get() = fallibleCode.isEvaluationResultReferenceCounted || catchBlock.isEvaluationResultReferenceCounted || convertsResult
    override val isEvaluationResultAnchored get() = fallibleCode.isEvaluationResultAnchored && catchBlock.isEvaluationResultAnchored && !convertsResult

    override val isCompileTimeConstant: Boolean get() = when (fallibleCode.modifiedContext.getEphemeralState(CallFrameExit).throws) {
        CallFrameExit.Occurrence.NEVER -> fallibleCode.isCompileTimeConstant
        CallFrameExit.Occurrence.GUARANTEED -> catchBlock.isCompileTimeConstant
        else -> false
    }

    override val type: BoundTypeReference? get() {
        val fallibleType = fallibleCode.type
        val catchType = catchBlock.type

        if (fallibleType == null || catchType == null) {
            return null
        }

        return fallibleType.closestCommonSupertypeWith(catchType)
    }

    private val seanHelper = SeanHelper()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            fallibleCode.semanticAnalysisPhase1(diagnosis)
            catchBlock.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        fallibleCode.setExpectedEvaluationResultType(type, diagnosis)
        catchBlock.setExpectedEvaluationResultType(type, diagnosis)
    }

    override fun markEvaluationResultUsed() {
        fallibleCode.markEvaluationResultUsed()
        catchBlock.markEvaluationResultUsed()
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            fallibleCode.semanticAnalysisPhase2(diagnosis)
            catchBlock.semanticAnalysisPhase2(diagnosis)
        }
    }

    override fun setExpectedReturnType(type: BoundTypeReference, diagnosis: Diagnosis) {
        fallibleCode.setExpectedReturnType(type, diagnosis)
        catchBlock.setExpectedReturnType(type, diagnosis)
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        // note that even a catch-all cannot make code nothrow! Errors fall through
        fallibleCode.setNothrow(boundary)
        catchBlock.setNothrow(boundary)
    }

    override val borrowsFrom: Set<BoundVariable> get() = fallibleCode.borrowsFrom + catchBlock.borrowsFrom

    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        fallibleCode.setEvaluationResultUsage(valueUsage)
        catchBlock.setEvaluationResultUsage(valueUsage)
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        fallibleCode.visitReadsBeyond(boundary, visitor)
        catchBlock.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        fallibleCode.visitWritesBeyond(boundary, visitor)
        catchBlock.visitWritesBeyond(boundary, visitor)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            fallibleCode.semanticAnalysisPhase3(diagnosis)
            catchBlock.semanticAnalysisPhase3(diagnosis)
        }
    }

    override fun toBackendIrExpression(): IrExpression {
        return IrTryCatchExpressionImpl(
            fallibleCode.toBackendIrAsImplicitEvaluationExpression(isEvaluationResultReferenceCounted),
            catchBlock.throwableVariable.backendIrDeclaration,
            catchBlock.catchCode.toBackendIrAsImplicitEvaluationExpression(isEvaluationResultReferenceCounted),
            type!!.toBackendIr(),
        )
    }
}

private class IrTryCatchExpressionImpl(
    override val fallibleCode: IrExpression,
    override val throwableVariable: IrVariableDeclaration,
    override val catchpad: IrExpression,
    override val evaluatesTo: IrType,
) : IrTryCatchExpression