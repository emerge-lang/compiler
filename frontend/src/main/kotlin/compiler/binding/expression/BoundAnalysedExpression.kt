package compiler.binding.expression

import compiler.ast.Expression
import compiler.ast.expression.AstAnalysedExpression
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression

/**
 * An expression for which other code does the phases 1 and 2 of the semantic analysis. Everything after that is up to the code
 * using this expression, as with any other.
 */
class BoundAnalysedExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstAnalysedExpression,
) : BoundExpression<Expression> by declaration.expression {
    override val modifiedContext get() = context

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
    override fun markEvaluationResultUsed() = Unit
    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) = Unit

    override fun toBackendIrStatement(): IrExecutable = declaration.expression.toBackendIrStatement()

    override fun toBackendIrExpression(): IrExpression {
        val temporary = declaration.evaluatedTemporary ?: return declaration.expression.toBackendIrExpression()
        return IrImplicitEvaluationExpressionImpl(IrCodeChunkImpl(emptyList()), IrTemporaryValueReferenceImpl(temporary))
    }
}
