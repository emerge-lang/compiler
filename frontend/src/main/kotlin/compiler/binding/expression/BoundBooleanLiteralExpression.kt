package compiler.binding.expression

import compiler.ast.expression.BooleanLiteralExpression
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrBooleanLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType

class BoundBooleanLiteralExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: BooleanLiteralExpression,
    val value: Boolean
) : BoundLiteralExpression<BooleanLiteralExpression> {
    override val type: BoundTypeReference get() = context.swCtx.bool.getBoundReferenceAssertNoTypeParameters(declaration.span)
    override val modifiedContext get()= context

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        // nothing to do: this expression can only ever have one type
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        // nothing to do
    }

    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        // not relevant
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit
    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit
    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit

    override val isEvaluationResultReferenceCounted = false
    override val isEvaluationResultAnchored = true
    override val isCompileTimeConstant = true

    override fun toBackendIrExpression(): IrExpression {
        return IrBooleanLiteralExpressionImpl(type.toBackendIr(), value)
    }
}

internal class IrBooleanLiteralExpressionImpl(
    override val evaluatesTo: IrType,
    override val value: Boolean,
) : IrBooleanLiteralExpression