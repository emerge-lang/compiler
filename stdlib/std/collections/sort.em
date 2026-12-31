package emerge.std.collections

import emerge.core.{Comparable, Comparator, NaturalOrder}

// sorts [self] in place, in the natural order of its elements
// @param T has to be [Comparable] because that is the natural order; to sort by something else, use [sortWith]
export fn sort<T : Comparable<T>>(capture self: mut Array<T>) {
    self.sortWith(NaturalOrder::<T>())
}

// sorts [self] in place, in the order that [comparator] defines. The sort is stable: elements that [comparator]
// considers equal keep their relative order.
export fn sortWith<T>(capture self: mut Array<T>, borrow comparator: read Comparator<in T>) {
    // insertion sort: simple, stable, in place, no recursion
    var i: UWord = 1
    while i < self.size {
        var j: UWord = i
        while j > 0 and comparator.compare(self[j], self[j - 1]) < 0 {
            tmp = self[j]
            set self[j] = self[j - 1]
            set self[j - 1] = tmp
            set j = j - 1
        }
        set i = i + 1
    }
}
