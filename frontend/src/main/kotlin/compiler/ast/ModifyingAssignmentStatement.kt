package compiler.ast

import compiler.ast.expression.AstAnalysedExpression
import compiler.ast.expression.AstIndexAccessExpression
import compiler.ast.expression.AstNonNullSharedValueReference
import compiler.ast.expression.AstRangeExpression
import compiler.ast.expression.AstSharedValueExpression
import compiler.ast.expression.IdentifierExpression
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.MemberAccessExpression
import compiler.ast.expression.NumericLiteralExpression
import compiler.binding.BoundModifyingAssignmentStatement
import compiler.binding.BoundStatement
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundIndexAccessExpression
import compiler.binding.expression.BoundInvocationExpression
import compiler.binding.expression.BoundMemberVariableReadExpression
import compiler.lexer.IdentifierToken
import compiler.lexer.KeywordToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken

/**
 * The functions that a [ModifyingAssignmentStatement] can invoke.
 */
class ModifyingAssignmentFunctions(
    /** changes the target itself, there is no assignment then */
    val inPlace: String,
    /** gives the new value to assign to the target */
    val regular: String,
)

val MODIFYING_ASSIGNMENT_OPERATORS: Map<Operator, ModifyingAssignmentFunctions> = mapOf(
    Operator.PLUS_ASSIGNMENT to ModifyingAssignmentFunctions("addToSelf", "plus"),
    Operator.MINUS_ASSIGNMENT to ModifyingAssignmentFunctions("subtractFromSelf", "minus"),
    Operator.TIMES_ASSIGNMENT to ModifyingAssignmentFunctions("multiplySelfBy", "times"),
    Operator.DIVIDE_ASSIGNMENT to ModifyingAssignmentFunctions("divideSelfBy", "divideBy"),
    Operator.AMPERSAND_ASSIGNMENT to ModifyingAssignmentFunctions("bitwiseAndSelfWith", "bitwiseAnd"),
    Operator.PIPE_ASSIGNMENT to ModifyingAssignmentFunctions("bitwiseOrSelfWith", "bitwiseOr"),
)

/**
 * `set target += operand`: invokes `target.addToSelf(operand)` if there is such a function, and otherwise is
 * `set target = target + operand`. Either way, all the expressions within `target` are evaluated only once.
 */
class ModifyingAssignmentStatement(
    val setKeyword: KeywordToken,
    val targetExpression: Expression,
    /** one of [MODIFYING_ASSIGNMENT_OPERATORS] */
    val operatorToken: OperatorToken,
    val operandExpression: Expression,
) : Statement {
    override val span = setKeyword.span

    val functions = MODIFYING_ASSIGNMENT_OPERATORS.getValue(operatorToken.operator)

    override fun bindTo(context: ExecutionScopedCTContext): BoundStatement<*> = when (targetExpression) {
        is IdentifierExpression -> bindTo(context, null, null, emptyList(), targetExpression)
        is MemberAccessExpression -> bindToWithMemberTarget(context, targetExpression)
        is AstIndexAccessExpression -> bindToWithIndexTarget(context, targetExpression)
        // reports that the target is not legal
        else -> buildAssignment(targetExpression, operandExpression).bindTo(context)
    }

    private fun bindToWithMemberTarget(context: ExecutionScopedCTContext, target: MemberAccessExpression): BoundStatement<*> {
        val isNullSafe = target.accessOperatorToken.operator == Operator.SAFEDOT
        if (target.valueExpression is IdentifierExpression && !isNullSafe) {
            // Evaluating it twice has no side effects, and the second time is before the operand is evaluated. The
            // variable has to be visible to the analysis because it can be a partially initialized `self`.
            return bindTo(context, null, null, emptyList(), target)
        }

        val holder = AstSharedValueExpression(target.valueExpression, isHeldByStatement = true)
        holder.bindTo(context)
        if (!isNullSafe) {
            return bindTo(context, holder, null, emptyList(), MemberAccessExpression(holder, target.accessOperatorToken, target.memberName))
        }

        return bindTo(
            context,
            holder,
            BoundInvocationExpression.NullSafeAccess(
                target.accessOperatorToken,
                MutableExecutionScopedCTContext.deriveConditionalFrom(holder.sharedValue!!.modifiedContext),
            ),
            emptyList(),
            MemberAccessExpression(
                AstNonNullSharedValueReference(holder),
                OperatorToken(Operator.DOT, target.accessOperatorToken.span),
                target.memberName,
            ),
        )
    }

    private fun bindToWithIndexTarget(context: ExecutionScopedCTContext, target: AstIndexAccessExpression): BoundStatement<*> {
        val holder = AstSharedValueExpression(target.valueExpression, isHeldByStatement = true)
        holder.bindTo(context)

        val sharedIndices = ArrayList<AstSharedValueExpression>(2)
        fun share(index: Expression): Expression {
            if (index is NumericLiteralExpression) {
                // the functions to read and to write can each determine the type of it
                return index
            }
            return AstSharedValueExpression(index, isHeldByStatement = true).also(sharedIndices::add)
        }

        val index = target.indexExpression
        val indexToEvaluateOnce = if (index is AstRangeExpression && !index.endInclusive) {
            // reading takes the start and end, writing takes the range
            AstRangeExpression(share(index.start), index.operator, share(index.end), endInclusive = false)
        } else {
            share(index)
        }

        return bindTo(
            context,
            holder,
            null,
            sharedIndices,
            AstIndexAccessExpression(
                holder,
                OperatorToken(Operator.SBRACE_OPEN, target.span),
                indexToEvaluateOnce,
                OperatorToken(Operator.SBRACE_CLOSE, target.span),
            ),
        )
    }

    /**
     * @param holder the object that [target] is a part of, already bound; if it can be shared
     * @param sharedIndices are evaluated by reading [target]
     * @param target can be bound multiple times
     */
    private fun bindTo(
        context: ExecutionScopedCTContext,
        holder: AstSharedValueExpression?,
        nullSafeAccess: BoundInvocationExpression.NullSafeAccess?,
        sharedIndices: List<AstSharedValueExpression>,
        target: Expression,
    ): BoundStatement<*> {
        val generatedSpan = operatorToken.span.deriveGenerated()
        val contextForRead = nullSafeAccess?.contextWhenReceiverNotNull ?: holder?.sharedValue?.modifiedContext ?: context
        val currentValue = target.bindTo(contextForRead)
        val operation = InvocationExpression(
            MemberAccessExpression(
                target,
                OperatorToken(Operator.DOT, generatedSpan),
                IdentifierToken(functions.regular, generatedSpan),
            ),
            null,
            listOf(operandExpression),
            targetExpression.span .. operandExpression.span,
        ).bindTo(
            contextForRead,
            candidateFilter = null,
            boundReceiver = currentValue,
            preferredFunction = BoundInvocationExpression.PreferredFunction(functions.inPlace, isApplicable = { !isFreshObject(currentValue) }),
        )
        val newValue = AstAnalysedExpression(operation)

        return BoundModifyingAssignmentStatement(
            context,
            this,
            holder?.sharedValue,
            nullSafeAccess,
            currentValue,
            operation,
            newValue,
            buildAssignment(target, newValue).bindTo(operation.modifiedContext),
            evaluatesNewValueBeforeAssignment = target is AstIndexAccessExpression,
            sharedIndices.map { it.sharedValue!! },
        )
    }

    private fun buildAssignment(target: Expression, value: Expression) = AssignmentStatement(
        setKeyword,
        target,
        OperatorToken(Operator.ASSIGNMENT, operatorToken.span),
        value,
    )

    companion object {
        /** Whether changes to [currentValue] would be lost: it is not what the target holds, but created by reading it. */
        fun isFreshObject(currentValue: BoundExpression<*>): Boolean = when (currentValue) {
            is BoundMemberVariableReadExpression -> currentValue.isFreshObject
            is BoundIndexAccessExpression -> currentValue.isFreshObject
            else -> false
        }
    }
}
