package compiler.binding.expression

import compiler.ast.expression.AstIdentityComparison
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrDropStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrIdentityComparisonExpressionImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression

/**
 * See [AstIdentityComparison]. The operands are evaluated left to right; the comparison itself has no effects and
 * cannot throw.
 */
class BoundIdentityComparisonExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstIdentityComparison,
    val lhs: BoundExpression<*>,
    val rhs: BoundExpression<*>,
) : BoundExpression<AstIdentityComparison> {
    override val modifiedContext: ExecutionScopedCTContext get() = rhs.modifiedContext

    override val type: BoundTypeReference by lazy {
        context.swCtx.bool.getBoundReferenceAssertNoTypeParameters(declaration.span)
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        lhs.semanticAnalysisPhase1(diagnosis)
        rhs.semanticAnalysisPhase1(diagnosis)
        lhs.markEvaluationResultUsed()
        rhs.markEvaluationResultUsed()
    }

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        // the result is always Bool, nothing to infer from that
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        lhs.semanticAnalysisPhase2(diagnosis)
        rhs.semanticAnalysisPhase2(diagnosis)

        // only the addresses are compared, no reference to either value outlives the comparison
        lhs.setEvaluationResultUsage(TransientValueUsage(lhs.declaration.span))
        rhs.setEvaluationResultUsage(TransientValueUsage(rhs.declaration.span))
    }

    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        // the result is a new Bool value, usage is irrelevant
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        lhs.setNothrow(boundary)
        rhs.setNothrow(boundary)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        lhs.semanticAnalysisPhase3(diagnosis)
        rhs.semanticAnalysisPhase3(diagnosis)
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        lhs.visitReadsBeyond(boundary, visitor)
        rhs.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        lhs.visitWritesBeyond(boundary, visitor)
        rhs.visitWritesBeyond(boundary, visitor)
    }

    override val isEvaluationResultReferenceCounted = false
    override val isEvaluationResultAnchored = true
    override val isCompileTimeConstant: Boolean
        get() = lhs.isCompileTimeConstant && rhs.isCompileTimeConstant

    override fun toBackendIrExpression(): IrExpression {
        val lhsTemporary = IrCreateTemporaryValueImpl(lhs.toBackendIrExpression())
        val rhsTemporary = IrCreateTemporaryValueImpl(rhs.toBackendIrExpression())
        val resultTemporary = IrCreateTemporaryValueImpl(IrIdentityComparisonExpressionImpl(
            IrTemporaryValueReferenceImpl(lhsTemporary),
            IrTemporaryValueReferenceImpl(rhsTemporary),
            type.toBackendIr(),
        ))

        val code = mutableListOf<IrExecutable>(lhsTemporary, rhsTemporary, resultTemporary)
        // the comparison doesn't keep the operands, so a reference counted operand has to be released again
        if (lhs.isEvaluationResultReferenceCounted) {
            code.add(IrDropStrongReferenceStatementImpl(IrTemporaryValueReferenceImpl(lhsTemporary)))
        }
        if (rhs.isEvaluationResultReferenceCounted) {
            code.add(IrDropStrongReferenceStatementImpl(IrTemporaryValueReferenceImpl(rhsTemporary)))
        }

        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(code),
            IrTemporaryValueReferenceImpl(resultTemporary),
        )
    }
}
