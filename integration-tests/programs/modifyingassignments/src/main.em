package modifyingassignments

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.std.collections.ArrayList
import emerge.core.range.UWordRange

// Collects the output. Operator functions cannot be given the standard output, and objects cannot refer to it.
class Log {
    var text: String = ""
    fn println(self: mut _, line: String) {
        set self.text += line + "\n"
    }
}

// prints when it is evaluated
fn traced<T>(log: mut Log, capture name: String, capture value: T) -> T {
    log.println("eval " + name)
    return value
}

class Counter {
    ref log: mut Log = init
    var n: S32 = init

    operator fn plus(self: read _, operand: S32) -> own Counter {
        self.log.println("plus")
        return Counter(self.log, self.n + operand)
    }

    operator fn addToSelf(self: mut _, operand: S32) -> Unit {
        self.log.println("addToSelf")
        set self.n += operand
    }

    operator fn plus(self: read _, operand: String) -> own Counter {
        self.log.println("plus String")
        return Counter(self.log, self.n + 100)
    }
}

class Plain {
    n: S32 = init
    operator fn minus(self: read _, operand: S32) -> own Plain = Plain(self.n - operand)
    operator fn times(self: read _, operand: S32) -> own Plain = Plain(self.n * operand)
}

operator fn multiplySelfBy(self: mut Counter, factor: S32) {
    self.log.println("top-level multiplySelfBy")
    set self.n *= factor
}

class Holder {
    ref log: mut Log = init
    var counter: mut Counter = init
    var name: String = init
    var number: S32 = 0

    get fn virtual(self) -> S32 {
        self.log.println("get")
        return self.number
    }
    set fn virtual(self: mut _, v: S32) {
        self.log.println("set")
        set self.number = v
    }

    get fn fresh(self) -> own Counter = Counter(self.log, self.number)
    set fn fresh(self: mut _, v: own Counter) {
        self.log.println("set fresh")
        set self.number = v.n
    }
}

class Key {
    index: UWord = init
}

// remembers the last key and value that were set
class Keyed {
    ref log: mut Log = init
    var key: read Key = init
    var value: String = init

    operator fn getAtIndex(self, borrow key: read Key) -> String {
        self.log.println("getAtIndex " + key.index.toString())
        return self.value
    }
    operator fn setAtIndex(self: mut _, capture key: read Key, capture value: String) {
        self.log.println("setAtIndex " + key.index.toString())
        set self.key = key
        set self.value = value
    }
}

class Sliced {
    var sum: UWord = 0
    operator fn slice(self, start: UWord, end: UWord) -> UWord = self.sum + end - start
    operator fn setAtIndex(self: mut _, borrow range: read UWordRange, value: UWord) {
        set self.sum = value + range.start
    }
}

class Constructed {
    var a: S32 = 5
    var b: S32
    constructor {
        set self.b = 1
        set self.b += self.a
        set self.a -= 2
    }
}

fn variables(log: mut Log) {
    log.println("-- variables")
    var x: S32 = 10
    set x += 5
    set x -= 1
    set x *= 2 + 1
    set x /= 2
    log.println(x.toString())
    set x &= 20
    set x |= 3
    log.println(x.toString())

    var s = "a"
    set s += "b"
    set s += s
    log.println(s)

    p1 = Plain(10)
    var p2 = p1
    set p2 -= 3
    set p2 *= 2
    log.println(p1.n.toString() + " " + p2.n.toString())
}

fn inPlace(log: mut Log) {
    log.println("-- in place")
    a: mut _ = Counter(log, 1)
    alias: read _ = a
    set a += 2
    set a *= 5
    log.println(alias.n.toString())

    var b: mut Counter = Counter(log, 1)
    bBefore: read _ = b
    set b += "x"
    log.println(bBefore.n.toString() + " " + b.n.toString())
}

fn members(log: mut Log) {
    log.println("-- members")
    h: mut _ = Holder(log, Counter(log, 1), "n")
    set traced::<mut Holder>(log, "holder", h).name += traced(log, "operand", "ame")
    log.println(h.name)
    set traced::<mut Holder>(log, "holder", h).counter += traced(log, "operand", 2)
    log.println(h.counter.n.toString())
    set traced::<mut Holder>(log, "holder", h).virtual += traced(log, "operand", 7)
    log.println(h.number.toString())
    set h.fresh += 1
    log.println(h.number.toString())
    set Holder(log, Counter(log, 1), "temporary").name += "x"

    c = Constructed()
    log.println(c.a.toString() + " " + c.b.toString())
}

fn elements(log: mut Log) {
    log.println("-- elements")
    numbers: mut _ = Array.new::<S32>(3, 1)
    set traced::<mut Array<S32>>(log, "array", numbers)[traced(log, "index", 1 as UWord)] += traced(log, "operand", 3)
    set numbers[$ - 1] += numbers[$ - 2]
    set numbers[0] += 10
    log.println(numbers[0].toString() + " " + numbers[1].toString() + " " + numbers[2].toString())

    var i: UWord = 0
    while i < numbers.size {
        set numbers[i] *= 2
        set i += 1
    }
    log.println(numbers[0].toString() + " " + numbers[1].toString() + " " + numbers[2].toString())

    strings: mut _ = ArrayList::<String>()
    strings.append("a")
    strings.append("b")
    set strings[traced(log, "index", 1 as UWord)] += "c"
    set strings[0] += strings[1]
    log.println(strings[0] + " " + strings[1])

    counters: mut Array<mut Counter> = [Counter(log, 1), Counter(log, 2)]
    set counters[traced(log, "index", 1 as UWord)] += 5
    log.println(counters[1].n.toString())

    keyed: mut _ = Keyed(log, Key(0), "v")
    set keyed[traced(log, "key", Key(4))] += "w"
    log.println(keyed.key.index.toString() + " " + keyed.value)
    set Keyed(log, Key(1), "t")[Key(2)] += "u"

    sliced: mut _ = Sliced()
    set sliced[traced(log, "start", 2 as UWord)..<traced(log, "end", 7 as UWord)] += 10
    log.println(sliced.sum.toString())
}

fn nullSafe(log: mut Log, capture name: String, capture h: mut Holder?) {
    log.println("-- null-safe, " + name)
    set h?.number += 3
    set traced::<mut Holder?>(log, "holder", h)?.name += traced(log, "operand", "ed")
    set h?.counter += traced(log, "operand", 4)
    set h?.virtual += traced(log, "operand", 5)
    log.println(h?.name ?: "null")
    log.println((h?.number ?: -1).toString())
    log.println((h?.counter?.n ?: -1).toString())
}

fn main(world: mut World) {
    log: mut _ = Log()

    variables(log)
    inPlace(log)
    members(log)
    elements(log)
    nullSafe(log, "null", null)
    nullSafe(log, "not null", Holder(log, Counter(log, 1), "nam"))
    StandardOut.take(world)!!.println(log.text)
}
