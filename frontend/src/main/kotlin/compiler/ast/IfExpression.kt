/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.ast

import compiler.ast.expression.ParenthesisedExpression
import compiler.binding.BoundCondition
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.expression.BoundIfExpression
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Span

class IfExpression (
    override val span: Span,
    /** `if`, or the keyword of the construct that is rewritten to this [IfExpression] */
    val ifKeyword: KeywordToken,
    val condition: Expression,
    val thenCode: Executable,
    val elseCode: Executable?
) : Expression {
    /**
     * Whether nothing but a space separates the condition from the code after it, all on a single line, e.g.
     * `if a 3 else 4`. False for everything that isn't written as an `if` in the source, e.g. the branches of a `when`.
     */
    val isHardToReadWithoutParentheses: Boolean
        get() = ifKeyword.keyword == Keyword.IF
            && !span.generated
            && span.fromLineNumber == span.toLineNumber
            && condition !is ParenthesisedExpression
            && thenCode !is AstCodeChunk

    override fun bindTo(context: ExecutionScopedCTContext): BoundIfExpression {
        val contextBeforeCondition: ExecutionScopedCTContext = MutableExecutionScopedCTContext.deriveFrom(context)
        val boundCondition = BoundCondition(contextBeforeCondition, condition.bindTo(contextBeforeCondition))

        val thenCodeAsChunk: AstCodeChunk = if (thenCode is AstCodeChunk) thenCode else AstCodeChunk(listOf(thenCode as Statement))
        val elseCodeAsChunk: AstCodeChunk? = if (elseCode == null) null else if (elseCode is AstCodeChunk) elseCode else AstCodeChunk(listOf(elseCode as Statement))

        val contextForThen = MutableExecutionScopedCTContext.deriveNewScopeFrom(
            boundCondition.modifiedContext,
            ExecutionScopedCTContext.Repetition.MAYBE,
        )
        val contextForElse = if (elseCodeAsChunk != null) MutableExecutionScopedCTContext.deriveNewScopeFrom(
            boundCondition.modifiedContext,
            ExecutionScopedCTContext.Repetition.MAYBE,
        ) else null

        return BoundIfExpression(
            boundCondition.modifiedContext,
            this,
            boundCondition,
            contextForThen,
            thenCodeAsChunk.bindTo(contextForThen),
            contextForElse,
            elseCodeAsChunk?.bindTo(contextForElse!!),
        )
    }
}