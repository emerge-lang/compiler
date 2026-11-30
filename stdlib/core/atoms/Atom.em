package emerge.core.atoms

// Every atom implements this without declaring it; the compiler adds the supertype and the implementation of equals.
// equals compares by identity: there is exactly one instance of every atom, so an atom is equal to itself and to
// nothing else. This makes `==` work on enums made of atoms, e.g. `typealias Color = Red | Green | Blue`.
// It is in a package of its own, so that it isn't imported by default: code rarely needs to name it, and may well
// want to declare an `Atom` of its own.
export interface Atom : const Equatable<Any?> {
    export override nothrow operator fn equals(self, borrow other: read Any?) -> Bool
}
