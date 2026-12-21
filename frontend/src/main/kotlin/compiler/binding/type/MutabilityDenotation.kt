package compiler.binding.type

import compiler.ast.type.TypeMutability

/**
 * What the mutability of a type is: a mutability that is known, or a mutability parameter `^m` that stands for any of
 * them; see [BoundTypeReference.mutabilityDenoted]. Equal for all the forms of the same one, so a `^m X` in generic
 * code denotes the same as that type with `^m` being inferred ([TypeVariable]).
 */
sealed interface MutabilityDenotation {
    /** a mutability that is known: `read`, `mut`, `const` or `own` */
    data class Concrete(val mutability: TypeMutability) : MutabilityDenotation

    /** a mutability parameter, see [BoundTypeParameter.isMutabilityParameter] */
    data class Parameter(val parameter: BoundTypeParameter) : MutabilityDenotation
}
