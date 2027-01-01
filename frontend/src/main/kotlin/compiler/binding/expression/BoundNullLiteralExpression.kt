package compiler.binding.expression

import compiler.ast.expression.NullLiteralExpression
import compiler.ast.type.TypeReference
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNullLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType

class BoundNullLiteralExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: NullLiteralExpression
) : BoundLiteralExpression<NullLiteralExpression> {
    override val modifiedContext get()= context

    private var expectedType: BoundTypeReference? = null
    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        expectedType = type
    }

    override val type: BoundTypeReference
        get() = context.swCtx.getBottomType(declaration.span)
            .withCombinedNullability(TypeReference.Nullability.NULLABLE)

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit
    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit
    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {}

    override val isEvaluationResultReferenceCounted = false
    override val isEvaluationResultAnchored = true
    override val isCompileTimeConstant = true

    override fun toBackendIrExpression(): IrExpression {
        return IrNullLiteralExpressionImpl(type.toBackendIr())
    }
}

internal class IrNullLiteralExpressionImpl(
    override val evaluatesTo: IrType,
) : IrNullLiteralExpression