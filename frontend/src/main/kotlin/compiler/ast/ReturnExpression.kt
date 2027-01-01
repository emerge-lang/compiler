package compiler.ast

import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundReturnExpression
import compiler.lexer.KeywordToken

class ReturnExpression(
    val returnKeyword: KeywordToken,
    val expression: Expression?,
) : Expression {
    override val span = if (expression == null) returnKeyword.span else returnKeyword.span .. expression.span

    override fun bindTo(context: ExecutionScopedCTContext) = BoundReturnExpression(context, this)
}