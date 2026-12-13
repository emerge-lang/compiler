package compiler.binding.type

import compiler.ast.type.TypeMutability

/**
 * Whether every value of this type is `const`, and so is everything reachable from it through its type arguments.
 * A type parameter is if its bound is.
 * @param readTypeArgumentsAllowed whether a type argument may also be `read`
 */
fun BoundTypeReference.isDeeplyConst(readTypeArgumentsAllowed: Boolean = false): Boolean = isDeeplyConst(readTypeArgumentsAllowed, isTypeArgument = false)

private fun BoundTypeReference.isDeeplyConst(readTypeArgumentsAllowed: Boolean, isTypeArgument: Boolean): Boolean = when (this) {
    is RootResolvedTypeReference -> {
        val mutabilityIsFine = mutability == TypeMutability.IMMUTABLE || (readTypeArgumentsAllowed && isTypeArgument && mutability == TypeMutability.READONLY)
        mutabilityIsFine && (arguments ?: emptyList()).all { it.isDeeplyConst(readTypeArgumentsAllowed, true) }
    }
    is BoundTypeArgument -> type.isDeeplyConst(readTypeArgumentsAllowed, true)
    is NullableTypeReference -> nested.isDeeplyConst(readTypeArgumentsAllowed, isTypeArgument)
    is BoundIntersectionTypeReference -> components.all { it.isDeeplyConst(readTypeArgumentsAllowed, isTypeArgument) }
    is BoundUnionTypeReference -> components.all { it.isDeeplyConst(readTypeArgumentsAllowed, isTypeArgument) }
    is GenericTypeReference -> !hasTypeVariables && boundIsDeeplyConst
    is ErroneousType -> true
    else -> false
}
