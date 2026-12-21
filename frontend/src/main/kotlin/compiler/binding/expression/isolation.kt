package compiler.binding.expression

import compiler.ast.VariableOwnership
import compiler.ast.type.TypeMutability
import compiler.binding.BoundVariable
import compiler.binding.type.BoundTypeReference

/**
 * Whether [value], used as described by [usage], can become part of an `own` object graph without that graph
 * referencing anything outside of it through a slot that is not `const`: it is `const` throughout, or it is an `own`
 * value that is handed over, ending its lifetime (see [ValueUsage.capturesIntoIsolatedGraph]).
 */
internal fun isIsolatedValue(value: BoundExpression<*>, usage: ValueUsage): Boolean {
    if (usage.usedAsType?.isDeeplyConst() == true) {
        return true
    }

    val type = value.type ?: return true
    if (type.isDeeplyConst()) {
        return true
    }

    return type.mutability == TypeMutability.OWN && usage.usageOwnership == VariableOwnership.CAPTURED
}

/**
 * Whether no value for this parameter can ever be isolated (see [isIsolatedValue]): it is borrowed, so an `own` value
 * given for it is not handed over, and nothing that is `const` throughout can be assigned to its type either. A
 * function that returns `own` and has such a parameter gives a `mut` value for every call it ever gets.
 */
internal fun BoundVariable.canNeverTakeIsolatedValue(): Boolean {
    if (ownershipAtDeclarationTime != VariableOwnership.CAPTURED) {
        val type = typeAtDeclarationTime ?: return false
        return !type.isDeeplyConst() && !type.isReferredInSlot && !TypeMutability.IMMUTABLE.isAssignableTo(type.mutability)
    }
    return false
}

/**
 * Whether what is stored in an object of this type, or passed to a function along with it, has to be isolated (see
 * [isIsolatedValue]): it is an `own` value that might be frozen, and could hold something that isn't `const`.
 */
internal fun BoundTypeReference.requiresIsolatedInflow(): Boolean =
    mutability == TypeMutability.OWN && !isTokenByBaseType() && !holdsOnlyConst()

/**
 * Whether using a value of [borrowedFrom] (see [BoundExpression.borrowsFrom]) as described by [usage] lets it escape
 * its `own` object graph: it is captured as anything but a `read` reference. Returning it is fine if the graph ends
 * with the function anyway: all the variables it is part of are local to the function, and not borrowed.
 */
internal fun escapesOwnObjectGraph(borrowedFrom: Set<BoundVariable>, usage: ValueUsage): Boolean {
    if (borrowedFrom.isEmpty() || usage.usageOwnership != VariableOwnership.CAPTURED || !usage.createsReference) {
        return false
    }
    if (usage.isHarmlessReadReference && !usage.capturesIntoIsolatedGraph) {
        return false
    }
    if (usage.leavesFunction && borrowedFrom.all { it.ownershipAtDeclarationTime == VariableOwnership.CAPTURED }) {
        return false
    }
    return true
}

/** @return how to refer to the `own` object graph of [borrowedFrom] in a diagnostic */
internal fun describeOwnObjectGraph(borrowedFrom: Set<BoundVariable>): String = borrowedFrom.joinToString(" and ") { "`${it.name}`" }

/**
 * Whether [usage] may change the value it uses, or what is reachable through it: it is `mut`, of a type parameter
 * that might be bound to `mut`, or `read` with type arguments that are `mut`.
 */
internal val ValueUsage.mayMutate: Boolean get() = usedWithMutabilityForAliasing.isMutable || (usedWithMutability == TypeMutability.READONLY && !isHarmlessReadReference)
