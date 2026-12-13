package compiler.binding.expression

import compiler.ast.VariableOwnership
import compiler.ast.type.TypeMutability
import compiler.binding.type.isDeeplyConst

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
