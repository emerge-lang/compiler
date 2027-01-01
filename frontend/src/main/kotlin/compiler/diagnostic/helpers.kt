package compiler.diagnostic

import compiler.binding.type.BoundTypeReference

internal fun List<BoundTypeReference?>.typeTupleToString(): String = joinToString(
    prefix = "(",
    transform = { it?.simpleName ?: "<unknown type>" },
    postfix = ")",
)