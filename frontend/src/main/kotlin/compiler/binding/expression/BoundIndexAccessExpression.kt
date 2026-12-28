package compiler.binding.expression

import compiler.ast.Expression
import compiler.ast.expression.AstIndexAccessExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.FunctionMissingAttributeDiagnostic.Companion.requireOperatorAttribute

class BoundIndexAccessExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstIndexAccessExpression,
    private val hiddenInvocation: BoundInvocationExpression,
    override val modifiedContext: ExecutionScopedCTContext,
) : BoundExpression<Expression> by hiddenInvocation {
    /** whether the value is created anew for every access. Available after [semanticAnalysisPhase2] */
    val isFreshObject: Boolean get() = hiddenInvocation.returnsFreshObject

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        hiddenInvocation.semanticAnalysisPhase2(diagnosis)

        requireOperatorAttribute(
            hiddenInvocation,
            this,
            diagnosis,
        )
    }
}