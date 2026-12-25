package emerge.core.range

// All the values from start up to and including endInclusive. Is empty if start > endInclusive. As opposed to
// [InputRange], this doesn't imply that the values can be enumerated.
export interface Interval<T : const Comparable<T>> {
    export get fn start(self) -> T
    export get fn endInclusive(self) -> T

    export operator fn contains(self, value: T) -> Bool
}
