package arrays

import emerge.std.Printable
import emerge.std.io.PrintStream
import emerge.std.collections.ArrayList
import emerge.core.reflection.typeOf
import emerge.core.reflection.ReflectionBaseType

class Tagged : Printable {
    tag: String = init

    export override fn printTo(self, borrow stream: mut PrintStream) {
        stream.put(self.tag)
    }
}

fn mk<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)

fn lit<T>(capture a: own T, capture b: own T) -> own Array<T> = [a, b]

fn emptyOf<T>() -> own Array<T> = Array.empty::<T>()

class GenHolder<T> {
    v: T = init

    fn arr<^m>(self: ^m _) -> mut Array<^m T> = Array.new::<^m T>(2, self.v)
}

fn holderOf<T>(capture v: own T) -> own GenHolder<T> = GenHolder(v)

interface Maker<R> {
    fn make<^m>(self: ^m _) -> Array<^m R>
}

class M<U> : Maker<U> {
    seed: U = init

    override fn make<^m>(self: ^m _) -> Array<^m U> = Array.new::<^m U>(2, self.seed)
}

fn viaMaker(borrow maker: read Maker<S32>) -> S32 {
    arr = maker.make()
    return arr[0] + arr[1]
}

fn sumOfRange(capture arr: read Array<S32>) -> S32 {
    var sum: S32 = 0
    foreach x in arr {
        set sum += x
    }
    return sum
}

class Weakly<T : Any> {
    weak: Weak<T> = init
}

// a Weak refers to its value, so this is own without the value being handed over
fn weaken<T : Any>(capture v: T) -> own Weakly<T> = Weakly(Weak(v))

fn nameOf<T>() -> String = typeOf::<T>().firstComponent().baseType.canonicalName

fn reifyTests(stdout: mut PrintStream) {
    stdout.println("-- reify")
    ints = mk(1234 as S32)
    stdout.println(ints[0].toString())
    stdout.println(sumS32(ints).toString())

    maybeInts = mk::<S32?>(null)
    if isNull(maybeInts[1]) {
        stdout.println("null")
    }
    someInts = mk::<S32?>(7 as S32)
    stdout.println(someInts[2]!!.toString())

    nestedBytes = mk::<Array<S8>>([1, 2])
    stdout.println(nestedBytes[0][1].toString())
    stdout.println(nestedBytes.size.toString())

    tagged = mk(Tagged("t"))
    tagged[1].printTo(stdout)
    stdout.println("")

    stdout.println("-- literal")
    stdout.println(sumS32(lit(5 as S32, 6 as S32)).toString())
    litMaybe = lit::<S32?>(null, 8 as S32)
    stdout.println(litMaybe[1]!!.toString())
    litBytes = lit::<Array<S8>>([1, 2], [1, 2])
    stdout.println(litBytes[1][0].toString())
    litTagged = lit(Tagged("a"), Tagged("b"))
    litTagged[1].printTo(stdout)
    stdout.println("")

    stdout.println("-- empty")
    stdout.println(emptyOf::<S8>().size.toString())
    stdout.println(emptyOf::<Bool>().size.toString())
    stdout.println(emptyOf::<S32?>().size.toString())
    stdout.println(emptyOf::<Tagged>().size.toString())
    stdout.println(emptyOf::<Array<S8>>().size.toString())

    stdout.println("-- holder")
    h = GenHolder(5 as S32)
    stdout.println(sumS32(h.arr()).toString())
    h2 = holderOf(9 as S32)
    stdout.println(sumS32(h2.arr()).toString())

    stdout.println("-- maker")
    m = M(21 as S32)
    stdout.println(viaMaker(m).toString())

    stdout.println("-- range")
    stdout.println(sumOfRange(ints).toString())

    stdout.println("-- nested")
    nested = mk::<Array<S32>>(mk(1234 as S32))
    stdout.println(sumS32(nested[2]).toString())
    nestedMaybe = mk::<Array<S32?>>(mk::<S32?>(7 as S32))
    stdout.println(nestedMaybe[0][2]!!.toString())

    stdout.println("-- arraylist")
    list: mut ArrayList<S32> = ArrayList::<S32>()
    list.append(40)
    list.append(2)
    var listSum: S32 = 0
    foreach x in list {
        set listSum += x
    }
    stdout.println(listSum.toString())

    stdout.println("-- weak")
    strong = Tagged("w")
    w = weaken(strong)
    stdout.println("weak ok")
    baseTypes: Array<ReflectionBaseType> = [
        typeOf::<S32>().firstComponent().baseType,
        typeOf::<String>().firstComponent().baseType,
        typeOf::<Array<S8>>().firstComponent().baseType
    ]
    stdout.println(baseTypes.getOrPanic(1).canonicalName)
    trimmedBaseTypes = baseTypes.slice(1, 3).trimmed()
    stdout.println("-- trimmed base types")
    stdout.println(trimmedBaseTypes.size.toString())
    stdout.println(trimmedBaseTypes.getOrPanic(0).canonicalName)
    stdout.println(trimmedBaseTypes.getOrPanic(1).canonicalName)
    stdout.println("-- typeOf")
    stdout.println(typeOf::<Array<S32>>().firstComponent().arguments.size.toString())
    if typeOf::<S32?>().firstComponent().nullable {
        stdout.println("nullable")
    }
    stdout.println(nameOf::<S32>())
    stdout.println(nameOf::<Array<S8>>())
    if typeOf::<S32>().firstComponent().baseType.isSubtypeOf(typeOf::<Any>().firstComponent().baseType) {
        stdout.println("S32 is Any")
    }
    stdout.println("-- reify end")
}
