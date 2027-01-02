package compiler.binding.expression

import compiler.InternalCompilerError
import compiler.ast.VariableOwnership
import compiler.ast.expression.AstAnalysedExpression
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.MemberAccessExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.effect.VariableLifetime
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.isAssignableTo
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * Adds an optional `copy()` invocation after an expression that can be autocopied.
 *
 * The invocation's context starts after the source expression was evaluated. Consequently, when no copy is needed,
 * its invocation join is empty and [modifiedContext] is equivalent to the source context. When a copy is inserted,
 * the parent uses the returned invocation for phase 3 and IR, while [AstAnalysedExpression] evaluates the source once
 * as the receiver.
 */
internal class AutocopyHandler(
    private val source: BoundExpression<*>,
    sourceModifiedContext: ExecutionScopedCTContext,
) {
    private val analysedSource = AstAnalysedExpression(source)
    private val copyInvocation: BoundInvocationExpression

    init {
        val generatedSpan = source.declaration.span.deriveGenerated()
        val boundReceiver = analysedSource.bindTo(sourceModifiedContext)
        copyInvocation = InvocationExpression(
            MemberAccessExpression(
                analysedSource,
                OperatorToken(Operator.DOT, generatedSpan),
                IdentifierToken(EmergeConstants.CoreModule.COPY_FN_NAME, generatedSpan),
            ),
            null,
            emptyList(),
            generatedSpan,
        ).bindTo(
            sourceModifiedContext,
            candidateFilter = null,
            boundReceiver = boundReceiver,
            operandUsagesAppliedByCaller = true,
        )
        copyInvocation.markResultAsNotBorrowing()
    }

    val modifiedContext: ExecutionScopedCTContext get() = copyInvocation.modifiedContext

    fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        copyInvocation.semanticAnalysisPhase1(diagnosis)
    }

    fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        copyInvocation.setExpectedEvaluationResultType(type, diagnosis)
    }

    /**
     * Applies [valueUsage], inserting a copy if the direct capture would otherwise be rejected. [applyOriginalUsage]
     * applies the original usage when no copy is inserted, or the generated copy invocation's receiver usage otherwise.
     *
     * @return the effective expression that the parent must use for phase 3 and IR generation.
     */
    fun applyEvaluationResultUsage(
        valueUsage: ValueUsage,
        diagnosis: Diagnosis,
        applyOriginalUsage: (ValueUsage) -> Unit,
    ): BoundExpression<*> {
        if (!shouldAutocopy(valueUsage)) {
            applyOriginalUsage(valueUsage)
            return source
        }

        copyInvocation.markEvaluationResultUsed()
        copyInvocation.semanticAnalysisPhase2(diagnosis)
        val receiverUsage = copyInvocation.receiverUsage
            ?: throw InternalCompilerError("The generated copy invocation has no receiver usage")
        applyOriginalUsage(receiverUsage)
        copyInvocation.setEvaluationResultUsage(valueUsage)
        return copyInvocation
    }

    fun isAutocopyNeeded(valueUsage: ValueUsage): Boolean = shouldAutocopy(valueUsage)

    private fun shouldAutocopy(valueUsage: ValueUsage): Boolean {
        if (valueUsage !is CreateReferenceValueUsage || valueUsage.usageOwnership != VariableOwnership.CAPTURED) {
            return false
        }

        val sourceType = source.type ?: return false
        val autocopyType = source.context.swCtx.autocopy.getBoundReferenceAssertNoTypeParameters(source.declaration.span)
        if (!sourceType.isAssignableTo(autocopyType)) {
            return false
        }

        if (valueUsage.capturesIntoIsolatedGraph && !isIsolatedValue(source, valueUsage)) {
            return true
        }

        return when (source) {
            is BoundIdentifierExpression -> isRejectedIdentifierCapture(source, valueUsage)
            is BoundMemberVariableReadExpression,
            is BoundIndexAccessExpression -> escapesOwnObjectGraph(source.borrowsFrom, valueUsage)
            else -> false
        }
    }

    private fun isRejectedIdentifierCapture(
        expression: BoundIdentifierExpression,
        valueUsage: ValueUsage,
    ): Boolean {
        val referral = expression.referral as? BoundIdentifierExpression.ReferringVariable ?: return false
        val variable = referral.variable
        val diagnosis = CollectingDiagnosis()
        val lifeState = expression.context.getEphemeralState(VariableLifetime, variable)
        val repetition = expression.context.getRepetitionBehaviorRelativeTo(variable.modifiedContext)
        VariableLifetime.handleUsage(lifeState, referral, valueUsage, repetition, diagnosis)
        return diagnosis.findings.any { it.severity >= Diagnostic.Severity.ERROR }
    }
}
