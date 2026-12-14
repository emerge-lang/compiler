package compiler.ast.type

/**
 * Whether a slot - a member variable, or an element of a generic structure (a type argument) - owns the object in it,
 * or merely refers to it.
 */
enum class SlotOwnership {
    /**
     * The object is part of the object graph of the holder: reading it through a reference to the holder gives it no
     * more mutability than that reference has, it is frozen along with the holder, and only an isolated value can go
     * into it. The default.
     */
    OWNED,

    /**
     * The object belongs to someone else: it keeps the mutability of the slot, whoever reads it, and isn't frozen
     * along with the holder. Written `ref`.
     */
    REF,
}
