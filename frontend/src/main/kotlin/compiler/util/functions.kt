package compiler.util

/**
infix fun Boolean?.nullableOr(other: Boolean?): Boolean? {
    if (this == null && other == null) {
        return null
    }
    return this == true || other == true
}

infix fun Boolean?.nullableAnd(other: Boolean?): Boolean? {
    if (this == null || other == null) {
        return null
    }

    return this && other
}
**/

infix fun <Input, Intermediate, Result> ((Input) -> Intermediate).andThen(other: (Intermediate) -> Result): (Input) -> Result = { other(this(it)) }