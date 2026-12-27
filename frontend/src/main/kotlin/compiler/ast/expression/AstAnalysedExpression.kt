package compiler.ast.expression

import compiler.ast.Expression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundAnalysedExpression
import compiler.binding.expression.BoundExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue

/**
 * Makes [expression], which is bound already, a part of another AST node.
 * @see BoundAnalysedExpression
 */
class AstAnalysedExpression(val expression: BoundExpression<*>) : Expression {
    override val span get() = expression.declaration.span

    /** if set, holds the result of [expression], which is then not evaluated where this expression is */
    var evaluatedTemporary: IrCreateTemporaryValue? = null

    override fun bindTo(context: ExecutionScopedCTContext) = BoundAnalysedExpression(context, this)
}
