package emerge.core

// Something that defines an order of values of another type. This is the basis of sorting and of ordered collections;
// when lambdas are added to the language, a lambda that projects an orderable value can slot in here as an
// implementation, e.g. `persons.sortBy(p => p.age)`.
export interface Comparator<T> {
    // @return a negative number if [a] comes before [b], 0 if [a] and [b] are equal in the order, a positive number
    // if [a] comes after [b]
    export fn compare(self, borrow a: read T, borrow b: read T) -> S8
}

// the natural order of any [Comparable] type, as a [Comparator]: [sort] uses this to delegate to [sortWith]
export class NaturalOrder<T : Comparable<T>> : Comparator<T> {
    export override fn compare(self, borrow a: read T, borrow b: read T) -> S8 = a.compareTo(b)
}
