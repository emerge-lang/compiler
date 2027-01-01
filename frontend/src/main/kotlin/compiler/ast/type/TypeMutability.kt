package compiler.ast.type

import compiler.lexer.Keyword
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability

/**
 * Models the mutability aspect of a type. The logic in this class works as if the enum instances were types
 * themselves, e.g.: [MUTABLE] is the set of all mutable objects, [IMMUTABLE] is the set of all immutable objects.
 * Hence, `MUTABLE.union(IMMUTABLE)` is the union-set of all mutable objects and all immutable objects; or, more simply,
 * the set of all [OWN] objects.
 */
enum class TypeMutability(
    val keyword: Keyword,
    val isMutable: Boolean,
) {
    MUTABLE(Keyword.MUTABLE, isMutable = true),
    READONLY(Keyword.READONLY, isMutable = false),
    IMMUTABLE(Keyword.IMMUTABLE, isMutable = false),
    OWN(Keyword.OWN, isMutable = true),
    ;

    infix fun isAssignableTo(targetMutability: TypeMutability): Boolean =
        this == targetMutability
            ||
        when (this) {
            OWN -> true
            MUTABLE, IMMUTABLE -> targetMutability == READONLY
            READONLY -> false
        }

    /**
     * When multiple values can be assigned to one location, that multitude of options
     * can be reasoned about by [Iterable.fold]ing the [TypeMutability] with this method.
     *
     * If both are identical, the same value will be returned. Otherwise, the return value is [READONLY],
     * as it is makes the least guarantees about the value. Hence, this method is associative.
     *
     * |`this`     |[other]    |result     |
     * |-----------|-----------|-----------|
     * |`MUTABLE`  |`MUTABLE`  |`MUTABLE`  |
     * |`MUTABLE`  |`READONLY` |`READONLY` |
     * |`MUTABLE`  |`IMMUTABLE`|`READONLY` |
     * |`MUTABLE`  |`OWN`|`MUTABLE`  |
     * |`READONLY` |`MUTABLE`  |`READONLY` |
     * |`READONLY` |`READONLY` |`READONLY` |
     * |`READONLY` |`IMMUTABLE`|`READONLY` |
     * |`READONLY` |`OWN`|`READONLY` |
     * |`IMMUTABLE`|`MUTABLE`  |`READONLY` |
     * |`IMMUTABLE`|`READONLY` |`READONLY` |
     * |`IMMUTABLE`|`IMMUTABLE`|`IMMUTABLE`|
     * |`IMMUTABLE`|`OWN`|`IMMUTABLE`|
     * |`OWN`|`MUTABLE`  |`MUTABLE`  |
     * |`OWN`|`READONLY` |`READONLY` |
     * |`OWN`|`IMMUTABLE`|`IMMUTABLE`|
     * |`OWN`|`OWN`|`OWN`|
     *
     * @return The [TypeMutability] that applies to the union of the sets of objects being described
     * by `this` and [other]. In other words: returns the mutability that expresses all abilities & guarantees that are
     * common to both `this` and [other].
     */
    fun union(other: TypeMutability?): TypeMutability = when {
        other == null || other == this -> this
        this == OWN -> other
        other == OWN -> this
        else -> READONLY
    }

    /**
     * When an object member with mutability `this` is accessed through a reference with mutability [limitingMutability],
     * the resulting value should have the mutability that is returned by this method. In other words: the mutability
     * of the object member (`this`) is limited to the mutability of the reference through which it is accessed ([limitingMutability]).
     */
    fun limitedTo(limitingMutability: TypeMutability?): TypeMutability {
        if (this == OWN) {
            // `own` object members are not allowed, so this should never happen.
            // If it does happen still, READONLY mutability will limit the damage.
            return READONLY
        }

        if (limitingMutability == null) {
            return this
        }

        return when(this) {
            MUTABLE -> when(limitingMutability) {
                MUTABLE -> MUTABLE
                READONLY -> READONLY
                // an owned object is frozen along with its holder, see compiler.ast.type.SlotOwnership
                IMMUTABLE -> IMMUTABLE
                OWN -> MUTABLE
            }
            READONLY -> if (limitingMutability == IMMUTABLE) IMMUTABLE else READONLY
            IMMUTABLE -> IMMUTABLE
            OWN -> error("unreachable")
        }
    }

    /**
     * |`this`     |[other]    |result     |
     * |-----------|-----------|-----------|
     * |`MUTABLE`  |`MUTABLE`  |`MUTABLE`  |
     * |`MUTABLE`  |`READONLY` |`MUTABLE`  |
     * |`MUTABLE`  |`IMMUTABLE`|`MUTABLE`  |
     * |`READONLY` |`MUTABLE`  |`MUTABLE`  |
     * |`READONLY` |`READONLY` |`READONLY` |
     * |`READONLY` |`IMMUTABLE`|`IMMUTABLE`|
     * |`IMMUTABLE`|`MUTABLE`  |`OWN`|
     * |`IMMUTABLE`|`READONLY` |`IMMUTABLE`|
     * |`IMMUTABLE`|`IMMUTABLE`|`IMMUTABLE`|
     * @return the [TypeMutability] that describes the intersection-set of `this` and [other]. In other words,
     * returns the mutability that describes the guarantees and constraints from both `this` and [other].
     */
    fun intersect(other: TypeMutability): TypeMutability = when(this) {
        MUTABLE -> when(other) {
            MUTABLE -> MUTABLE
            READONLY -> MUTABLE
            IMMUTABLE -> OWN
            OWN -> OWN
        }
        READONLY -> when(other) {
            READONLY -> READONLY
            IMMUTABLE -> IMMUTABLE
            else -> other.intersect(this)
        }
        IMMUTABLE -> when(other) {
            IMMUTABLE -> IMMUTABLE
            else -> other.intersect(this)
        }
        OWN -> OWN
    }

    fun mayBeAliasedWith(other: TypeMutability): Boolean {
        if (this == READONLY || other == READONLY) {
            return true
        }

        if ((this == IMMUTABLE || this == MUTABLE) && this == other) {
            return true
        }

        return false
    }

    fun toBackendIr(): IrTypeMutability = when (this) {
        IMMUTABLE -> IrTypeMutability.IMMUTABLE
        READONLY -> IrTypeMutability.READONLY
        MUTABLE -> IrTypeMutability.MUTABLE
        OWN -> IrTypeMutability.OWN
    }

    override fun toString() = keyword.text
}
