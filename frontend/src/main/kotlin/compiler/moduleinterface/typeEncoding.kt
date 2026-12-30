package compiler.moduleinterface

import compiler.InternalCompilerError
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstMutabilityTypeArgument
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.AstTypeArgument
import compiler.ast.type.AstUnionType
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.SlotOwnership
import compiler.ast.type.TypeReference
import compiler.binding.basetype.BoundBaseType
import compiler.binding.type.BoundIntersectionTypeReference
import compiler.binding.type.BoundTypeArgument
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.BoundUnionTypeReference
import compiler.binding.type.ErroneousType
import compiler.binding.type.GenericTypeReference
import compiler.binding.type.NullableTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.binding.type.TypeVariable
import compiler.lexer.IdentifierToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * @return an AST type that resolves to a type equivalent to `this`, without needing any imports: base types are
 * mentioned by their canonical name, type parameters by their simple name.
 * @param isHidden whether code in other modules must not get to know about a base type; `Any` takes its place
 */
internal fun BoundTypeReference.toSelfContainedAst(isHidden: (BoundBaseType) -> Boolean): TypeReference = when (this) {
    is NullableTypeReference -> nested.toSelfContainedAst(isHidden).withNullability(TypeReference.Nullability.NULLABLE)
    is RootResolvedTypeReference -> {
        val name = if (isHidden(baseType)) EmergeConstants.CoreModule.ANY_TYPE_NAME else baseType.canonicalName
        AstAbsoluteTypeReference(
            name,
            arguments?.takeUnless { isHidden(baseType) }?.mapIndexed { index, argument ->
                argument.toSelfContainedAst(baseType.typeParameters?.getOrNull(index)?.isMutabilityParameter == true, isHidden)
            },
            TypeReference.Nullability.UNSPECIFIED,
            mutability.takeIf { mutabilityParameter == null },
            Span.UNKNOWN,
            mutabilityParameter?.nameOfMutabilityParameter?.let(::IdentifierToken),
        )
    }
    is GenericTypeReference -> NamedTypeReference(
        simpleName = parameter.name,
        nullability = if (isNarrowed) TypeReference.Nullability.NOT_NULLABLE else TypeReference.Nullability.UNSPECIFIED,
        mutability = givenMutability,
        span = Span.UNKNOWN,
        mutabilityParameter = mutabilityParameter?.nameOfMutabilityParameter?.let(::IdentifierToken),
        limitedToMutability = mutabilityParameter?.carriedMutability,
    )
    is BoundIntersectionTypeReference -> AstIntersectionType(
        components.map { it.toSelfContainedAst(isHidden) as AstSimpleTypeReference },
        Span.UNKNOWN,
    )
    is BoundUnionTypeReference -> AstUnionType(components.map { it.toSelfContainedAst(isHidden) }, Span.UNKNOWN)
    is BoundTypeArgument -> throw InternalCompilerError("A type argument is not a type of its own: $this")
    is TypeVariable,
    is ErroneousType -> throw InternalCompilerError("$this cannot appear in the declarations of a valid module")
}

private fun BoundTypeArgument.toSelfContainedAst(isMutability: Boolean, isHidden: (BoundBaseType) -> Boolean): AstTypeArgument {
    if (isMutability) {
        val parameterName = type.nameOfMutabilityParameter
        return AstMutabilityTypeArgument(
            if (parameterName == null) type.mutability else null,
            parameterName?.let(::IdentifierToken),
            Span.UNKNOWN,
        )
    }

    // also for wildcards: they are `out` the bound of the parameter, which is what the type is
    return AstSpecificTypeArgument(variance, type.toSelfContainedAst(isHidden), isRef = ownership == SlotOwnership.REF)
}

/** of a reference to a mutability parameter or a carrier of one (see [BoundTypeReference.mutabilityCarrier]); `null` for other carriers */
private val BoundTypeReference.nameOfMutabilityParameter: String? get() = when (this) {
    is GenericTypeReference -> parameter.name
    else -> (mutabilityParameter as? GenericTypeReference)?.parameter?.name
}
