package compiler.ast.type

import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.Span

sealed interface AstTypeArgument {
    val variance: TypeVariance
    val span: Span?
}

/**
 * Type parameterization on the referencing side.
 * @see TypeParameter
 */
data class AstSpecificTypeArgument(
    override val variance: TypeVariance,
    val type: TypeReference,
    /** whether the elements are referred to rather than owned, see [SlotOwnership.REF] */
    val isRef: Boolean = false,
) : AstTypeArgument {
    override val span: Span? = type.span

    override fun toString(): String {
        var str = ""
        if (variance != TypeVariance.UNSPECIFIED) {
            str += variance.name.lowercase()
            str += " "
        }
        if (isRef) {
            str += "ref "
        }

        return str + type.toString()
    }
}

/**
 * A mutability as the type argument for a mutability parameter, e.g. the `mut` in `Range<mut, Foo>` for
 * `class Range<^m, E>`: either a keyword ([mutability]) or another mutability parameter ([mutabilityParameter]).
 */
data class AstMutabilityTypeArgument(
    val mutability: TypeMutability?,
    val mutabilityParameter: IdentifierToken?,
    override val span: Span?,
) : AstTypeArgument {
    override val variance = TypeVariance.UNSPECIFIED

    override fun toString(): String = mutability?.toString() ?: "^${mutabilityParameter!!.value}"
}

class AstWildcardTypeArgument private constructor(
    override val variance: TypeVariance,
    override val span: Span? = null,
) : AstTypeArgument {
    override fun toString(): String = Operator.TIMES.text

    companion object {
        val INSTANCE = AstWildcardTypeArgument(TypeVariance.UNSPECIFIED)

        operator fun invoke(variance: TypeVariance, span: Span) = AstWildcardTypeArgument(variance, span)
    }
}