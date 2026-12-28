package emerge.core

import emerge.core.range.{EmptyRangeException, Interval}

// Something that has a total order. compareTo is what the operators `<`, `<=`, `>` and `>=` invoke.
export interface Comparable<T> {
    // @return a negative number if this is less than [other], 0 if they are equal in the order, a positive number if this
    // is greater than [other]
    export operator fn compareTo(self, borrow other: read T) -> S8
}

// @return [self], or [bound] if [self] is less than it
export fn coerceAtLeast<T : Comparable<T>>(capture self: T, bound: T) -> T = if (self < bound) bound else self

// @return [self], or [bound] if [self] is greater than it
export fn coerceAtMost<T : Comparable<T>>(capture self: T, bound: T) -> T = if (self > bound) bound else self

// @return the value in [range] that is closest to [self]
// @throws EmptyRangeException if [range] is empty
export fn coerceIn<T : const Comparable<T>>(capture self: T, borrow range: read Interval<T>) -> T {
    start = range.start
    endInclusive = range.endInclusive
    if start > endInclusive {
        throw EmptyRangeException()
    }
    return self.coerceAtLeast(start).coerceAtMost(endInclusive)
}
