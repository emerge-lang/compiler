package compiler.ast.type

import compiler.binding.context.CTContext
import compiler.binding.type.BoundTypeParameter
import compiler.lexer.IdentifierToken
import compiler.lexer.Span

/**
 * Type parameterization on the declaring side.
 * @see AstTypeArgument
 */
data class TypeParameter(
    val variance: TypeVariance,
    val name: IdentifierToken,
    val bound: TypeReference?,
    val span: Span = name.span .. bound?.span,
    /**
     * `^m`: a parameter that stands for a mutability (`read`, `mut` or `const`) rather than a type; it is used in the
     * place of a mutability keyword, `^m Foo`
     */
    val isMutabilityParameter: Boolean = false,
) {
    fun bindTo(context: CTContext): BoundTypeParameter {
        return BoundTypeParameter(this, context)
    }

    override fun toString(): String {
        var str = ""
        if (variance != TypeVariance.UNSPECIFIED) {
            str += variance.name.lowercase()
            str += " "
        }

        if (isMutabilityParameter) {
            str += "^"
        }
        str += name.value

        if (bound != null) {
            str += " : "
            str += bound.toString()
        }

        return str
    }
}