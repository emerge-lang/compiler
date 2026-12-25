package compiler.binding.expression

import compiler.ast.Expression
import compiler.ast.expression.BinaryExpression
import compiler.ast.expression.NumericLiteralExpression
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.diagnostic.Diagnosis
import compiler.lexer.NumericLiteralToken
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNumericComparisonExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference
import io.github.tmarsteel.emerge.backend.api.ir.IrType

class BoundComparisonExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: BinaryExpression,
    val hiddenCompareInvocation: BoundInvocationExpression,
    val predicate: IrNumericComparisonExpression.Predicate,
) : BoundExpression<Expression> by hiddenCompareInvocation {
    override val type get() = context.swCtx.bool.getBoundReferenceAssertNoTypeParameters(declaration.operator.token.span)

    private val boundZeroConstant = NumericLiteralExpression(
        NumericLiteralToken(declaration.span.deriveGenerated(), "0")
    ).bindTo(context)

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        hiddenCompareInvocation.semanticAnalysisPhase1(diagnosis)
        boundZeroConstant.semanticAnalysisPhase1(diagnosis)
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        hiddenCompareInvocation.semanticAnalysisPhase2(diagnosis)
        hiddenCompareInvocation.type?.let { compareResultType ->
            boundZeroConstant.setExpectedEvaluationResultType(compareResultType, diagnosis)
        }
        boundZeroConstant.semanticAnalysisPhase2(diagnosis)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        hiddenCompareInvocation.semanticAnalysisPhase3(diagnosis)
        boundZeroConstant.semanticAnalysisPhase3(diagnosis)
    }

    override fun toBackendIrExpression(): IrExpression {
        /*
        For numeric comparisons, this entire "call compareTo, and then compare the result to 0" seems overkill - and
        it is! Luckily, LLVM has intrinsics for three-way comparison, and simplifies this to a single icmp opcode
        (even at optimization level 1 of 3!)

        %tmp1 = call i8 @llvm.ucmp.i8.i32(i32 %lhs, i32 %rhs)
        %tmp2 = icmp sgt i8 %tmp1, 0

        gets optimized to

        %tmp2 = icmp ugt i32 %lhs, %rhs
         */

        val lhsTemporary = IrCreateTemporaryValueImpl(
            hiddenCompareInvocation.toBackendIrExpression()
        )
        val rhsTemporary = IrCreateTemporaryValueImpl(
            boundZeroConstant.toBackendIrExpression()
        )
        val comparisonTemporary = IrCreateTemporaryValueImpl(
            IrNumericComparisonExpressionImpl(
                IrTemporaryValueReferenceImpl(lhsTemporary),
                IrTemporaryValueReferenceImpl(rhsTemporary),
                predicate,
                context.swCtx.bool.irReadNotNullReference,
            )
        )

        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(
                listOf(
                    lhsTemporary,
                    rhsTemporary,
                    comparisonTemporary,
                )
            ),
            IrTemporaryValueReferenceImpl(comparisonTemporary),
        )
    }
}

private class IrNumericComparisonExpressionImpl(
    override val lhs: IrTemporaryValueReference,
    override val rhs: IrTemporaryValueReference,
    override val predicate: IrNumericComparisonExpression.Predicate,
    override val evaluatesTo: IrType,
) : IrNumericComparisonExpression