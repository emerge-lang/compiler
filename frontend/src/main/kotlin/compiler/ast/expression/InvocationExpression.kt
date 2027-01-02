package compiler.ast.expression

import compiler.InternalCompilerError
import compiler.ast.Expression
import compiler.ast.Expression.Companion.chain
import compiler.ast.type.AstTypeArgument
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundInvocationExpression
import compiler.lexer.Operator
import compiler.lexer.Span

class InvocationExpression(
    /**
     * The target of the invocation. e.g.:
     * * `doStuff()` => `IdentifierExpression(doStuff)`
     * * `obj.doStuff()` => `MemberAccessExpression(obj, doStuff)`
     */
    val targetExpression: Expression,
    val typeArguments: List<AstTypeArgument>?,
    val argumentExpressions: List<Expression>,
    override val span: Span,
) :Expression {
    override fun bindTo(context: ExecutionScopedCTContext): BoundInvocationExpression = bindTo(context, null, BoundInvocationExpression.DisambiguationBehavior.AllParametersDisambiguate)

    fun bindTo(
        context: ExecutionScopedCTContext,
        candidateFilter: BoundInvocationExpression.CandidateFilter?,
        disambiguationBehavior: BoundInvocationExpression.DisambiguationBehavior = BoundInvocationExpression.DisambiguationBehavior.AllParametersDisambiguate,
        boundReceiver: BoundExpression<*>? = (targetExpression as? MemberAccessExpression)?.valueExpression?.bindTo(context),
        // with ?., the arguments are only evaluated if the receiver is not null
        nullSafeAccess: BoundInvocationExpression.NullSafeAccess? = (targetExpression as? MemberAccessExpression)
            ?.accessOperatorToken
            ?.takeIf { it.operator == Operator.SAFEDOT }
            ?.let { BoundInvocationExpression.NullSafeAccess(it, MutableExecutionScopedCTContext.deriveConditionalFrom(boundReceiver?.modifiedContext ?: context)) },
        boundArguments: List<BoundExpression<*>> = argumentExpressions.chain(nullSafeAccess?.contextWhenReceiverNotNull ?: boundReceiver?.modifiedContext ?: context).toList(),
        operandUsagesAppliedByCaller: Boolean = false,
        preferredFunction: BoundInvocationExpression.PreferredFunction? = null,
        /** for error recovery after an unsafe traversal was reported: select overloads as if the receiver were non-null */
        dispatchOnNonNullReceiver: Boolean = false,
        /** true when the caller completed both receiver phases and owns its diagnostics and effects */
        receiverAlreadyAnalysed: Boolean = false,
    ): BoundInvocationExpression {
        val contextForArguments = nullSafeAccess?.contextWhenReceiverNotNull ?: boundReceiver?.modifiedContext ?: context
        val contextAfterArguments = boundArguments.lastOrNull()?.modifiedContext ?: contextForArguments
        val functionNameToken = when (targetExpression) {
            is MemberAccessExpression -> targetExpression.memberName
            is IdentifierExpression -> targetExpression.identifier
            else -> throw InternalCompilerError("What the heck is going on?? The parser should never have allowed this!")
        }

        return BoundInvocationExpression(
                contextAfterArguments,
            context,
            this,
            boundReceiver,
            nullSafeAccess,
            functionNameToken,
            boundArguments,
            candidateFilter,
            disambiguationBehavior,
            operandUsagesAppliedByCaller,
            preferredFunction,
            dispatchOnNonNullReceiver,
            receiverAlreadyAnalysed,
        )
    }
}