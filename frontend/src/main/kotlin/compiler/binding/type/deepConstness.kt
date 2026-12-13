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

/**
 * Whether an object of this type can hold nothing but `const` values, so that nothing that is not `const` can flow
 * into it: objects of const classes, and arrays of elements that are const throughout.
 */
fun BoundTypeReference.holdsOnlyConst(): Boolean = when (this) {
    is RootResolvedTypeReference -> baseType.isConst || (baseType == baseType.context.swCtx.array && arguments?.singleOrNull()?.isDeeplyConst() == true)
    is NullableTypeReference -> nested.holdsOnlyConst()
    is BoundIntersectionTypeReference -> components.any { it.holdsOnlyConst() }
    is BoundUnionTypeReference -> components.all { it.holdsOnlyConst() }
    is ErroneousType -> true
    else -> false
}

/**
 * Whether values of this type may be tokens by their base types alone, whatever the type arguments are. Tokens are
 * never frozen, so what they consist of needn't be isolated. A type that may only be a token because of a type
 * argument, e.g. `Box<T>`, is not: `T` may well be bound to something that is no token.
 */
fun BoundTypeReference.isTokenByBaseType(): Boolean = when (this) {
    is RootResolvedTypeReference -> !baseType.isNonToken && mutability != TypeMutability.IMMUTABLE
    is NullableTypeReference -> nested.isTokenByBaseType()
    is BoundIntersectionTypeReference -> components.all { it.isTokenByBaseType() }
    is BoundUnionTypeReference -> components.all { it.isTokenByBaseType() }
    else -> false
}

/**
 * Whether nothing can be changed through a reference of this type, whatever it is instantiated with: it is `const`
 * throughout, or `read` in all instantiations.
 */
val BoundTypeReference.cannotChangeThrough: Boolean get() = isDeeplyConst() || isReadInAllInstantiations
