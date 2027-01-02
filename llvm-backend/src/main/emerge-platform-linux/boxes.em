package emerge.platform

import emerge.core.reflection.ReflectionBaseType
import emerge.std.Printable
import emerge.std.io.PrintStream
import emerge.core.hash.{Hashable, HashState}

class S8Box : const Any & Hashable & Equatable<S8> & Comparable<S8> & Printable & Autocopy {
    value: S8 = init

    export override nothrow operator fn equals(self, borrow other: S8) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: S8) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> S8Box = identityCopy(self)
}

// holds an array when it is referenced as one of the supertypes of Array, e.g. Any or Iterable.
// It is a token class as the array may hold tokens.
token class ArrayBox {
    ref value: Array<out Any?> = init
}

class U8Box : const Any & Hashable & Equatable<U8> & Comparable<U8> & Printable & Autocopy {
    value: U8 = init

    export override nothrow operator fn equals(self, borrow other: U8) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: U8) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> U8Box = identityCopy(self)
}

class S16Box : const Any & Hashable & Equatable<S16> & Comparable<S16> & Printable & Autocopy {
    value: S16 = init

    export override nothrow operator fn equals(self, borrow other: S16) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: S16) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> S16Box = identityCopy(self)
}

class U16Box : const Any & Hashable & Equatable<U16> & Comparable<U16> & Printable & Autocopy {
    value: U16 = init

    export override nothrow operator fn equals(self, borrow other: U16) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: U16) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> U16Box = identityCopy(self)
}

class S32Box : const Any & Hashable & Equatable<S32> & Comparable<S32> & Printable & Autocopy {
    value: S32 = init

    export override nothrow operator fn equals(self, borrow other: S32) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: S32) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> S32Box = identityCopy(self)
}

class U32Box : const Any & Hashable & Equatable<U32> & Comparable<U32> & Printable & Autocopy {
    value: U32 = init

    export override nothrow operator fn equals(self, borrow other: U32) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: U32) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> U32Box = identityCopy(self)
}

class S64Box : const Any & Hashable & Equatable<S64> & Comparable<S64> & Printable & Autocopy {
    value: S64 = init

    export override nothrow operator fn equals(self, borrow other: S64) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: S64) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> S64Box = identityCopy(self)
}

class U64Box : const Any & Hashable & Equatable<U64> & Comparable<U64> & Printable & Autocopy {
    value: U64 = init

    export override nothrow operator fn equals(self, borrow other: U64) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: U64) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> U64Box = identityCopy(self)
}

class F32Box : const Any & Autocopy {
    value: F32 = init

    export override fn copy(self) -> F32Box = identityCopy(self)
}

class F64Box : const Any & Autocopy {
    value: F64 = init

    export override fn copy(self) -> F64Box = identityCopy(self)
}

class SWordBox : const Any & Hashable & Equatable<SWord> & Comparable<SWord> & Printable & Autocopy {
    value: SWord = init

    export override nothrow operator fn equals(self, borrow other: SWord) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: SWord) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> SWordBox = identityCopy(self)
}

class UWordBox : const Any & Hashable & Equatable<UWord> & Comparable<UWord> & Printable & Autocopy {
    value: UWord = init

    export override nothrow operator fn equals(self, borrow other: UWord) -> Bool = self.value.equals(other)

    export override nothrow operator fn compareTo(self, borrow other: UWord) -> S8 = self.value.compareTo(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> UWordBox = identityCopy(self)
}

class BoolBox : const Any & Hashable & Equatable<Bool> & Printable & Autocopy {
    value: Bool = init

    export override nothrow operator fn equals(self, borrow other: Bool) -> Bool = self.value.equals(other)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy(self) -> BoolBox = identityCopy(self)
}

class ReflectionBaseTypeBox : const Any {
    value: ReflectionBaseType = init
}

private nothrow intrinsic fn identityCopy<T : Any>(borrow v: T) -> T