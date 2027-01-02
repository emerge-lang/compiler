package compiler.binding.expression

import compiler.ast.Expression
import compiler.ast.expression.AstIndexAccessExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.FunctionMissingAttributeDiagnostic.Companion.requireOperatorAttribute
import compiler.diagnostic.NothrowViolationDiagnostic

class BoundIndexAccessExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstIndexAccessExpression,
    private val hiddenInvocation: BoundInvocationExpression,
    modifiedContext: ExecutionScopedCTContext,
) : BoundExpression<Expression> by hiddenInvocation {
    private val autocopyHandler = AutocopyHandler(this, modifiedContext)
    override val modifiedContext: ExecutionScopedCTContext get() = autocopyHandler.modifiedContext

    /** whether the value is created anew for every access. Available after [semanticAnalysisPhase2] */
    val isFreshObject: Boolean get() = hiddenInvocation.returnsFreshObject

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        hiddenInvocation.semanticAnalysisPhase1(diagnosis)
        autocopyHandler.semanticAnalysisPhase1(diagnosis)
    }

    override fun markEvaluationResultUsed() {
        hiddenInvocation.markEvaluationResultUsed()
    }

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        hiddenInvocation.setExpectedEvaluationResultType(type, diagnosis)
        autocopyHandler.setExpectedEvaluationResultType(type, diagnosis)
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        hiddenInvocation.setNothrow(boundary)
    }

    internal fun applyAutocopyEvaluationResultUsage(valueUsage: ValueUsage, diagnosis: Diagnosis): BoundExpression<*> {
        return autocopyHandler.applyEvaluationResultUsage(valueUsage, diagnosis, hiddenInvocation::setEvaluationResultUsage)
    }

    internal fun isAutocopyNeededForCapture(valueUsage: ValueUsage): Boolean = autocopyHandler.isAutocopyNeeded(valueUsage)

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        hiddenInvocation.semanticAnalysisPhase2(diagnosis)

        requireOperatorAttribute(
            hiddenInvocation,
            this,
            diagnosis,
        )
    }
}