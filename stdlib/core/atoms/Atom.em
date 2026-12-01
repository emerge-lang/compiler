package emerge.core.atoms

import emerge.core.hash.Hashable

// Every atom implements this without declaring it; the compiler adds the supertype and the implementations.
//
// equals compares by identity: there is exactly one instance of every atom, so an atom is equal to itself and to
// nothing else. This makes `==` work on enums made of atoms, e.g. `typealias Color = Red | Green | Blue`.
//
// hashInto adds one value to the hash state, derived from the simple name of the atom alone: the polynomial rolling
// hash of the name (as String.hashInto with PolynomialRollingHash.default() computes it), in 32 bits. It is the same
// on every compilation and every target, and doesn't change when the atom moves to another package; it does change
// when the atom is renamed. An atom can declare its own hashInto, e.g. to keep its hash across a rename: any hash is
// consistent with equality by identity.
//
// It is in a package of its own, so that it isn't imported by default: code rarely needs to name it, and may well
// want to declare an `Atom` of its own.
export interface Atom : const Equatable<Any?> & Hashable {
    export override nothrow operator fn equals(self, borrow other: read Any?) -> Bool
}
