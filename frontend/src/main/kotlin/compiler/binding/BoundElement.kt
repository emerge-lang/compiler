package compiler.binding

import compiler.binding.context.CTContext

/**
 * Anything that resulted from AST and that can have compile-time checks.
 */
interface BoundElement<out AstNode> : SemanticallyAnalyzable {
    /**
     * The context this element has been bound to.
     */
    val context: CTContext

    /**
     * The node that was bound to [context].
     */
    val declaration: AstNode
}