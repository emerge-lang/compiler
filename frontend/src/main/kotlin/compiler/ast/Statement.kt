package compiler.ast

import compiler.binding.BoundExecutable
import compiler.binding.BoundStatement
import compiler.binding.context.ExecutionScopedCTContext

/**
 * Something that can be executed. All expressions are executable (because executing an expression means evaluating
 * it within a certain context). Unless this is a compound (like e.g. [IfExpression]), any [Statement] can only
 * declare one variable. [AstCodeChunk]s, by nature, can declare many.
 */
interface Statement : Executable {
    fun bindTo(context: ExecutionScopedCTContext): BoundStatement<*>

    companion object {
        fun Sequence<Statement>.chain(initialContext: ExecutionScopedCTContext): Sequence<BoundExecutable<*>> {
            return sequence {
                val iterator = iterator()
                var contextCarry = initialContext
                while (iterator.hasNext()) {
                    val next = iterator.next().bindTo(contextCarry)
                    yield(next)
                    contextCarry = next.modifiedContext
                }
            }
        }
        fun Iterable<Statement>.chain(initialContext: ExecutionScopedCTContext): Sequence<BoundExecutable<*>> = asSequence().chain(initialContext)
    }
}