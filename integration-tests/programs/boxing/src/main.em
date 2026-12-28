package boxing

import emerge.platform.World
import emerge.platform.panic
import emerge.std.collections.ArrayList
import emerge.std.io.{IOException, StandardOut}

// Values of primitive types are held in objects ("boxes") where the type is generic, a supertype or nullable. The same
// is true for arrays, except for nullable ones. This program is about the lifetime of these boxes; it doesn't print
// more than it has to, so that valgrind finds only what goes wrong with them.
fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    genericFunctions()
    genericMembers()
    supertypes()
    nullables()
    branches()
    coalescing()
    casts()
    smartCasts()
    collections()
    initializers()
    interfaces()
    memberAccess()
    exceptions()
    globals()
    stdout.println("done")
}

private fn assert(v: Bool) {
    if not v {
        panic("Assertion failed")
    }
}

class Obj {
    n: S32 = init
    fn getN(self) -> S32 = self.n
    fn getArray(self) -> const Array<S32> = [self.n]
}

class Holder<T> {
    var v: T = init
}

fn id<T>(capture x: T) -> T = x
fn consume<T>(capture x: T) {}
fn borrowOnly<T>(borrow x: read T) {}
fn first<T>(capture a: T, capture b: T) -> T {
    return a
}
fn maybe(n: S32) -> S32? = if (n > 0) n else null
fn maybeArray(n: S32) -> const Array<S32>? = if (n > 0) [n, n] else null
fn maybeObj(n: S32) -> Obj? = if (n > 0) Obj(n) else null
fn anyOf(n: S32) -> const Any = n
fn anyOfArray(n: S32) -> const Any {
    array: const Array<S32> = [n, n, n]
    return array
}

private fn genericFunctions() {
    consume::<S32>(1)
    consume::<S32?>(2)
    consume::<const Array<S32>>([1, 2])
    borrowOnly::<S32>(3)
    assert(id::<S32>(5) == 5)
    assert(first::<S32>(6, 7) == 6)
    assert(id::<const Array<S32>>([1, 2, 3]).size == 3)
    assert(not isNull(id::<S32?>(8)))
    assert(isNull(id::<S32?>(null)))
    // the result is not used
    id::<S32>(9)
    id::<S32?>(9)
}

private fn genericMembers() {
    numbers: mut _ = Holder::<S32>(1)
    assert(numbers.v == 1)
    set numbers.v = 2
    assert(numbers.v == 2)
    assert(id::<S32>(numbers.v) == 2)

    nullable: mut _ = Holder::<S32?>(3)
    assert((nullable.v ?: 0) == 3)
    set nullable.v = null
    set nullable.v = 4
    consume::<S32?>(nullable.v)

    arrays: mut _ = Holder::<const Array<S32>>([1, 2])
    set arrays.v = [1, 2, 3]
    assert(arrays.v.size == 3)
}

private fn supertypes() {
    x: const Any = 5
    y: const Any = x
    var z: const Any = "a string"
    set z = 6
    set z = y
    consume::<const Any>(7)
    array: const Array<S32> = [1, 2]
    set z = array
    consume::<const Any>(array)
    u: S32 | String = 8
    consume::<S32 | String>(u)
}

private fn nullables() {
    var x: S32? = 1
    set x = 2
    set x = null
    set x = maybe(3)
    y = x
    assert((x ?: 0) == 3)
    consume::<S32?>(x)
    set x = 4
    set x = 5
    assert(not isNull(y))
    assert(isNull(maybe(0)))

    var a: const Array<S32>? = maybeArray(1)
    set a = null
    set a = [1]
    assert(not isNull(a))
}

private fn branches() {
    pick(true)
    pick(false)
    tryPick(true)
    tryPick(false)
    // the results are not used
    if (isNull(maybe(1))) maybe(2) else maybe(3)
}

private fn pick(b: Bool) {
    array: const Array<S32> = [1, 2]
    asAny: const Any = if (b) 5 else "a string"
    assert((asAny is S32) == b)
    nullable: S32? = if (b) 6 else null
    assert(isNull(nullable) == (not b))
    arrayOrNumber: const Any = if (b) array else 7
    assert((arrayOrNumber is S32) == (not b))
    consume::<const Any>(if (b) 8 else "a string")
    sum = (if (b) 1 else 2) + 1
    assert(sum > 1)
}

private fn tryPick(b: Bool) {
    nullable: S32? = try {
        failIf(b)
        4
    } catch e {
        null
    }
    assert(isNull(nullable) == b)
    asAny: const Any = try {
        failIf(b)
        "a string"
    } catch e {
        5
    }
    assert((asAny is S32) == b)
    nested: const Any = try {
        failIf(b)
        if (b) 6 else "a string"
    } catch e {
        if (b) 7 else [1, 2]
    }
    assert((nested is S32) == b)
    nestedNullable: S32? = try {
        failIf(b)
        if (b) null else 8
    } catch e {
        maybe(9)
    }
    assert((nestedNullable ?: 0) == (if (b) 9 else 8))
}

private fn coalescing() {
    assert((maybe(1) ?: 2) == 1)
    assert((maybe(0) ?: 2) == 2)
    stillNullable = maybe(0) ?: maybe(3)
    assert(not isNull(stillNullable))
    assert((maybeArray(0) ?: [1, 2, 3]).size == 3)
    assert((maybeObj(0) ?: Obj(4)).n == 4)
    assert(coalesceOrReturn(1) == 1)
    assert(coalesceOrReturn(0) == -1)
}

private fn coalesceOrReturn(n: S32) -> S32 {
    maybeObj(n) ?: return -1
    maybe(n) ?: return -2
    x = maybe(n) ?: return -3
    return x
}

private fn casts() {
    assert(maybe(5)!! == 5)
    maybe(5)!!
    x = maybe(6)
    assert(x!! == 6)
    assert(maybeArray(1)!!.size == 2)

    assert((anyOf(7) as S32) == 7)
    assert((anyOfArray(7) as const Array<S32>).size == 3)
    assert(isNull(anyOf(8) as? String))
    assert(((anyOf(9) as? S32) ?: 0) == 9)
    anyOf(10) as? String
    assert(((anyOfArray(12) as? const Array<S32>) ?: [1]).size == 3)
    assert(((anyOf(12) as? const Array<S32>) ?: [1]).size == 1)
    anyOfArray(12) as? const Array<S32>
    upcast = 11 as const Any
    assert(upcast is S32)
    assert((upcast as S32) == 11)
}

private fn smartCasts() {
    x = anyOf(1)
    if x is S32 {
        assert(x == 1)
        consume::<S32>(x)
        consume::<const Any>(x)
    }
    var y: S32? = maybe(2)
    if not isNull(y) {
        assert(y == 2)
        set y = 3
        set y = null
    }
    var z: const Any = anyOfArray(3)
    if z is const Array<S32> {
        assert(z.size == 3)
        set z = 4
    }
    assert(z is S32)
}

private fn collections() {
    nullables: mut Array<S32?> = Array.new::<S32?>(3, 1)
    set nullables[0] = 2
    set nullables[1] = null
    set nullables[1] = maybe(3)
    assert((nullables[1] ?: 0) == 3)
    assert(nullables[0]!! == 2)

    anys: const Array<const Any> = [1, "a string", 2]
    assert(anys[0] is S32)

    list: mut _ = ArrayList::<S32>()
    foreach i in (0 as S32)..<50 {
        list.append(i)
    }
    set list[3] = 100
    assert(list[3] == 100)
    assert(list.removeAtIndex(0) == 0)
    var sum: S32 = 0
    foreach i in list {
        set sum = sum + i
    }
    assert(sum == 1322)
    loops()
}

private fn loops() {
    list: mut _ = ArrayList::<Obj>()
    foreach i in (0 as S32)..<30 {
        list.append(Obj(i))
    }
    var sum: S32 = 0
    foreach o in list {
        copy = Obj(o.n)
        if copy.n == 3 {
            continue
        }
        if copy.n == 10 {
            break
        }
        set sum = sum + copy.n
    }
    assert(sum == 42)
    assert(findIn(list, 5).n == 5)
}

private fn findIn(capture list: read ArrayList<Obj>, n: S32) -> read Obj {
    foreach o in list {
        if o.n == n {
            return o
        }
    }
    panic("not found")
}

class Initialized {
    byInitializer: Obj = Obj(1)
    boxed: S32? = 2
    array: Array<S32> = [1, 2]
    var assigned: Obj = Obj(3)

    nothrow constructor {
        local: mut _ = Obj(4)
        set self.assigned = local
    }
}

private fn initializers() {
    x = Initialized()
    assert(x.byInitializer.n + (x.boxed ?: 0) + x.assigned.n == 7)
}

interface Source<T : const Any?> : const NonToken {
    fn produce(self: const _) -> T
}
class Constant<T : const Any?> : Source<T> {
    v: T = init
    override fn produce(self: const _) -> T = self.v
}
class Five : Source<S32> {
    override fn produce(self: const _) -> S32 = 5
}
interface Sink<T> {
    fn put(self: mut _, x: T)
}
class Sum : Sink<S32> {
    var sum: S32 = 0
    override fn put(self: mut _, x: S32) {
        set self.sum = self.sum + x
    }
}
fn putTwice<T>(borrow sink: mut Sink<T>, capture x: T) {
    sink.put(x)
    sink.put(x)
}

private fn interfaces() {
    numbers: const Array<S32> = [1, 2, 3]
    ofArray: const Source<const Array<S32>> = Constant(numbers)
    assert(ofArray.produce().size == 3)
    assert(ofArray.produce().size == 3)
    ofNumber: const Source<S32> = Constant::<S32>(4)
    assert(ofNumber.produce() == 4)
    five: const Source<S32> = Five()
    assert(five.produce() == 5)
    sum: mut _ = Sum()
    putTwice::<S32>(sum, 6)
    assert(sum.sum == 12)
    assert((1 as S32).coerceAtLeast(3 as S32) == 3)
    assert((9 as S32).coerceIn((3 as S32)..=5) == 5)
}

class Outer {
    var inner: Obj = init
    var maybeInner: Obj? = null
}

private fn memberAccess() {
    assert(Obj(1).n == 1)
    assert(Outer(Obj(2)).inner.n == 2)
    assert(maybeObj(3)!!.n == 3)
    n = maybeObj(4)?.n
    assert((n ?: 0) == 4)
    assert(isNull(maybeObj(0)?.n))
    assert((maybeObj(4)?.getN() ?: 0) == 4)
    assert(isNull(maybeObj(0)?.getN()))
    maybeObj(4)?.getN()
    assert((maybeObj(4)?.getArray() ?: [1, 2]).size == 1)

    outer: mut _ = Outer(Obj(5))
    takeObj(outer.inner)
    set outer.maybeInner = Obj(6)
    takeObj(outer.maybeInner!!)
    assert(id::<read Obj>(outer.inner).n == 5)
}

private fn takeObj(borrow o: read Obj) {
    assert(o.n > 0)
}

class Failure : IOException {
    nothrow constructor {
        mixin ThrowableTrait("expected")
    }
}
fn failIf(b: Bool) {
    if b {
        throw Failure()
    }
}
fn failWith<T>(capture x: T, capture y: T) -> T {
    failIf(true)
    return x
}

private fn catchEndsWithLoop() {
    try {
        failIf(true)
    } catch e {
        foreach i in (0 as S32)..<2 {
            consume::<S32>(i)
        }
    }
}

private fn catchEndsWithIf(b: Bool) {
    try {
        failIf(true)
    } catch e {
        if b {
            maybe(1)
        }
    }
}

private fn startsWithLoop<T>(capture x: T, capture y: T) -> T {
    foreach i in (0 as S32)..<2 {
        consume::<S32>(i)
    }
    return x
}

private fn exceptions() {
    catchEndsWithLoop()
    catchEndsWithIf(true)
    catchEndsWithIf(false)
    assert(startsWithLoop::<S32>(1, 2) == 1)
    try {
        failWith::<S32>(1, 2)
        panic("must fail")
    } catch e {}
    try {
        failWith::<S32?>(maybe(3), null)
        panic("must fail")
    } catch e {}
    try {
        failWith::<const Array<S32>>([1], [2])
        panic("must fail")
    } catch e {}
}

globalNullable: S32? = 1
globalAny: const Any = 2
globalComputed: S32? = maybe(3)

private fn globals() {
    assert((globalNullable ?: 0) == 1)
    assert(globalAny is S32)
    assert((globalComputed ?: 0) == 3)
}
