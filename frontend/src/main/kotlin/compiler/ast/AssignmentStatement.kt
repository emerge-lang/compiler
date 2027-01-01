package compiler.ast

import compiler.ast.expression.*
import compiler.binding.*
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.expression.BoundInvocationExpression
import compiler.lexer.IdentifierToken
import compiler.lexer.KeywordToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import io.github.tmarsteel.emerge.backend.SET_AT_INDEX_FN_NAME

class AssignmentStatement<out Target : Expression>(
    val setKeyword: KeywordToken,
    val targetExpression: Target,
    val assignmentOperatorToken: OperatorToken,
    val valueExpression: Expression,
    val considerSettersOnMemberVariableAssignment: Boolean = true,
) : Statement {

    override val span = setKeyword.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundStatement<*> {
        when (targetExpression) {
            is IdentifierExpression -> {
                val boundValue = valueExpression.bindTo(context)
                @Suppress("UNCHECKED_CAST")
                return BoundVariableAssignmentStatement(
                    boundValue.modifiedContext,
                    this as AssignmentStatement<IdentifierExpression>,
                    targetExpression.identifier,
                    boundValue
                )
            }
            is MemberAccessExpression -> {
                val boundTargetObject = targetExpression.valueExpression.bindTo(context)
                val nullSafeAccess = targetExpression.accessOperatorToken
                    .takeIf { it.operator == Operator.SAFEDOT }
                    ?.let { BoundInvocationExpression.NullSafeAccess(it, MutableExecutionScopedCTContext.deriveConditionalFrom(boundTargetObject.modifiedContext)) }
                val boundValue = valueExpression.bindTo(nullSafeAccess?.contextWhenReceiverNotNull ?: boundTargetObject.modifiedContext)
                @Suppress("UNCHECKED_CAST")
                return BoundObjectMemberAssignmentStatement(
                    context,
                    boundValue.modifiedContext,
                    this as AssignmentStatement<MemberAccessExpression>,
                    boundTargetObject,
                    nullSafeAccess,
                    targetExpression.memberName.value,
                    considerSettersOnMemberVariableAssignment,
                    boundValue,
                )
            }
            is AstIndexAccessExpression -> {
                val generatedSpan = span.deriveGenerated()
                val indexedValue = AstSharedValueExpression(targetExpression.valueExpression)
                val hiddenInvocation = InvocationExpression(
                    MemberAccessExpression(
                        indexedValue,
                        OperatorToken(Operator.DOT, generatedSpan),
                        IdentifierToken(SET_AT_INDEX_FN_NAME, generatedSpan),
                    ),
                    null,
                    listOf(
                        AstIndexExpressionScope(targetExpression.indexExpression, indexedValue),
                        AstAfterIndexExpression(valueExpression, indexedValue),
                    ),
                    generatedSpan,
                )
                @Suppress("UNCHECKED_CAST")
                return BoundIndexAssignmentStatement(
                    this as AssignmentStatement<AstIndexAccessExpression>,
                    hiddenInvocation.bindTo(context),
                )
            }
            else -> {
                val boundTarget = targetExpression.bindTo(context)
                val boundValue = valueExpression.bindTo(boundTarget.modifiedContext)
                return BoundIllegalTargetAssignmentStatement(
                    boundValue.modifiedContext,
                    this,
                    boundTarget,
                    boundValue,
                )
            }
        }
    }
}