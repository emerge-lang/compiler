package emerge.platform

import emerge.core.reflection.ReflectionBaseType
import emerge.std.Printable
import emerge.std.io.PrintStream
import emerge.core.hash.{Hashable, HashState}

class S8Box : Hashable & Printable {
    value: S8 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

// holds an array when it is referenced as one of the supertypes of Array, e.g. Any or Iterable.
// It is a token class as the array may hold tokens.
token class ArrayBox {
    value: Array<out Any?> = init
}

class U8Box : Hashable & Printable {
    value: U8 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class S16Box : Hashable & Printable {
    value: S16 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class U16Box : Hashable & Printable {
    value: U16 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class S32Box : Hashable & Printable {
    value: S32 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class U32Box : Hashable & Printable {
    value: U32 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class S64Box : Hashable & Printable {
    value: S64 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class U64Box : Hashable & Printable {
    value: U64 = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class F32Box {
    value: F32 = init
}

class F64Box {
    value: F64 = init
}

class SWordBox : Hashable & Printable {
    value: SWord = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class UWordBox : Hashable & Printable {
    value: UWord = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class BoolBox : Hashable & Printable {
    value: Bool = init

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.value.hashInto(state)
    }

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.value.printTo(stream)
    }
}

class ReflectionBaseTypeBox {
    value: ReflectionBaseType = init
}