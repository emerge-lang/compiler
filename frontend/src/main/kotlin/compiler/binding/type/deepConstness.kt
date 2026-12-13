package compiler.binding.type

import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeVariance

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
 * Whether nothing can be changed through a reference of this type, whatever it is instantiated with: it is `read` or
 * `const`, and so is what its type arguments let reach, except for `in` type arguments, through which nothing can be
 * read. Through a `read Array<mut Box>`, the boxes can be changed.
 */
val BoundTypeReference.cannotChangeThrough: Boolean get() = when (this) {
    is RootResolvedTypeReference -> (mutability == TypeMutability.READONLY || mutability == TypeMutability.IMMUTABLE)
        && (arguments ?: emptyList()).all { it.variance == TypeVariance.IN || it.type.cannotChangeThrough }
    is NullableTypeReference -> nested.cannotChangeThrough
    is BoundIntersectionTypeReference -> components.all { it.cannotChangeThrough }
    is BoundUnionTypeReference -> components.all { it.cannotChangeThrough }
    is GenericTypeReference -> !hasTypeVariables && boundIsDeeplyConst
    is ErroneousType -> true
    else -> false
}

/**
 * Objects don't know the mutability of the references they hold, so a check at runtime cannot tell an `Array<mut Foo>`
 * from an `Array<read Foo>`: a type check or cast can only produce `read` type arguments, or ones of const classes,
 * which are `const` anyway.
 * @return the first type argument of this type, at any depth, that is neither; a type parameter is left to the check
 * at runtime, and nothing is read through an `in` type argument
 */
fun BoundTypeReference.firstTypeArgumentNotCheckableAtRuntime(): BoundTypeReference? = when (this) {
    is RootResolvedTypeReference -> (arguments ?: emptyList()).asSequence()
        .filter { it.variance != TypeVariance.IN && it.astNode !is AstWildcardTypeArgument }
        .map { it.type }
        .firstNotNullOfOrNull { argumentType ->
            val nonNullable = (argumentType as? NullableTypeReference)?.nested ?: argumentType
            val itselfIsCheckable = nonNullable !is RootResolvedTypeReference || nonNullable.baseType.isConst || nonNullable.mutability == TypeMutability.READONLY
            if (itselfIsCheckable) argumentType.firstTypeArgumentNotCheckableAtRuntime() else argumentType
        }
    is NullableTypeReference -> nested.firstTypeArgumentNotCheckableAtRuntime()
    is BoundIntersectionTypeReference -> components.firstNotNullOfOrNull { it.firstTypeArgumentNotCheckableAtRuntime() }
    is BoundUnionTypeReference -> components.firstNotNullOfOrNull { it.firstTypeArgumentNotCheckableAtRuntime() }
    else -> null
}
