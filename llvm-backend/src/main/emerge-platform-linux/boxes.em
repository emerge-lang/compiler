package emerge.platform

import emerge.core.reflection.ReflectionBaseType
import emerge.std.Printable
import emerge.std.io.PrintStream
import emerge.core.hash.{Hashable, HashState}

class S8Box : Hashable & Printable & Copyable {
    value: S8 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> S8Box = identityCopy(self)
}

// holds an array when it is referenced as one of the supertypes of Array, e.g. Any or Iterable.
// It is a token class as the array may hold tokens.
token class ArrayBox {
    value: Array<out Any?> = init
}

class U8Box : Hashable & Printable & Copyable {
    value: U8 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> U8Box = identityCopy(self)
}

class S16Box : Hashable & Printable & Copyable {
    value: S16 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> S16Box = identityCopy(self)
}

class U16Box : Hashable & Printable & Copyable {
    value: U16 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> U16Box = identityCopy(self)
}

class S32Box : Hashable & Printable & Copyable {
    value: S32 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> S32Box = identityCopy(self)
}

class U32Box : Hashable & Printable & Copyable {
    value: U32 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> U32Box = identityCopy(self)
}

class S64Box : Hashable & Printable & Copyable {
    value: S64 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> S64Box = identityCopy(self)
}

class U64Box : Hashable & Printable & Copyable {
    value: U64 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> U64Box = identityCopy(self)
}

class F32Box {
    value: F32 = init
}

class F64Box {
    value: F64 = init
}

class SWordBox : Hashable & Printable & Copyable {
    value: SWord = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> SWordBox = identityCopy(self)
}

class UWordBox : Hashable & Printable & Copyable {
    value: UWord = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> UWordBox = identityCopy(self)
}

class BoolBox : Hashable & Printable & Copyable {
    value: Bool = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }

    export override fn copy<_>(self) -> BoolBox = identityCopy(self)
}

class ReflectionBaseTypeBox {
    value: ReflectionBaseType = init
}

private nothrow intrinsic fn identityCopy<T : Any>(borrow v: T) -> T