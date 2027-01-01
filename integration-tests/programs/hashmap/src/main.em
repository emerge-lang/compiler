package hashmap

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.core.hash.PolynomialRollingHash
import emerge.std.collections.{Map, HashMap, MapSet, Set, ArrayList}
import emerge.std.io.PrintStream

fn lookup(m: Map<String, String>, key: String) -> String {
    return m[key] ?: "<empty>"
}

// k10 .. k99, with the values 10 .. 99; after removing k0 .. k9 some buckets are left empty
fn ninetyEntries() -> HashMap<String, UWord> {
    var m = HashMap::<String, UWord>(PolynomialRollingHash.default())
    var i: UWord = 0
    while i < 100 {
        set m["k" + i.toString()] = i
        set i += 1
    }
    set i = 0
    while i < 10 {
        m.remove("k" + i.toString())
        set i += 1
    }
    return m
}

fn exerciseIteration(stdout: mut PrintStream) {
    var empty = HashMap::<String, UWord>(PolynomialRollingHash.default())
    var emptyRange = empty.asRange()
    stdout.println(emptyRange.size.toString())
    try {
        stdout.println(emptyRange.front.key)
    } catch e {
        stdout.println("front: " + (e.message ?: "?"))
    }
    try {
        stdout.println(emptyRange.back.key)
    } catch e {
        stdout.println("back: " + (e.message ?: "?"))
    }
    emptyRange.popFront()
    emptyRange.popBack()
    stdout.println(emptyRange.size.toString())

    // "b" goes into bucket 0 and "a" into bucket 5; removing "b" leaves bucket 0 empty, but not null
    var emptied = HashMap::<String, UWord>(PolynomialRollingHash.default())
    set emptied["a"] = 1 as UWord
    set emptied["b"] = 2 as UWord
    emptied.remove("b")
    foreach entry in emptied {
        stdout.println(entry.key + "=" + entry.value.toString())
    }

    var forwardKeys = ArrayList::<String>()
    var forwardSum: UWord = 0
    var forward = ninetyEntries().asRange()
    stdout.println(forward.size.toString())
    while forward.size > 0 {
        entry = forward.front
        forwardKeys.append(entry.key)
        set forwardSum += entry.value
        forward.popFront()
    }
    stdout.println(forwardKeys.size.toString())
    stdout.println(forwardSum.toString())

    var backwardKeys = ArrayList::<String>()
    var backward = ninetyEntries().asRange()
    while backward.size > 0 {
        backwardKeys.append(backward.back.key)
        backward.popBack()
    }
    var reversed = backwardKeys.size == forwardKeys.size
    var i: UWord = 0
    while reversed and i < forwardKeys.size {
        set reversed = forwardKeys[i].equals(backwardKeys[backwardKeys.size - 1 - i])
        set i += 1
    }
    stdout.println(reversed.toString())

    var bothEnds = ninetyEntries().asRange()
    var bothEndsCount: UWord = 0
    var bothEndsSum: UWord = 0
    while bothEnds.size > 0 {
        set bothEndsSum += bothEnds.front.value
        bothEnds.popFront()
        set bothEndsCount += 1
        if bothEnds.size > 0 {
            set bothEndsSum += bothEnds.back.value
            bothEnds.popBack()
            set bothEndsCount += 1
        }
    }
    stdout.println(bothEndsCount.toString())
    stdout.println(bothEndsSum.toString())
}

fn sameAs<T : Equatable<in T>>(a: T, b: T) -> Bool = a.equals(b)

fn exerciseNumericKeys(stdout: mut PrintStream) {
    var squares = HashMap::<U32, U64>(PolynomialRollingHash.default())
    var i: U32 = 0
    while i < 100 {
        set squares[i] = i.toU64() * i.toU64()
        set i += 1
    }
    set squares[7 as U32] = 1 as U64
    stdout.println(squares.size.toString())
    stdout.println(squares[7 as U32]?.toString() ?: "<empty>")
    stdout.println(squares[99 as U32]?.toString() ?: "<empty>")
    stdout.println(squares[100 as U32]?.toString() ?: "<empty>")
    stdout.println(squares.contains(12 as U32).toString())
    squares.remove(12 as U32)
    stdout.println(squares.contains(12 as U32).toString())

    stdout.println(sameAs::<S8>(-3, -3).toString())
    stdout.println(sameAs::<S8>(-3, 3).toString())
    stdout.println(sameAs::<U64>(5000000000, 5000000000).toString())
    stdout.println(sameAs::<U64>(5000000000, 705032704).toString())
    stdout.println(sameAs(true, true).toString())
    stdout.println(sameAs(true, false).toString())
}

fn sumSetElements(elements: Set<U32>) -> U32 {
    var sum: U32 = 0
    foreach element in elements {
        set sum += element
    }
    return sum
}

fn exerciseSetIteration(stdout: mut PrintStream) {
    var empty = MapSet.newHashSet::<U32>(PolynomialRollingHash.default())
    stdout.println(sumSetElements(empty).toString())

    var numbers = MapSet.newHashSet::<U32>(PolynomialRollingHash.default())
    numbers.add(1)
    numbers.add(2)
    numbers.add(3)
    numbers.add(2)
    stdout.println(sumSetElements(numbers).toString())
}

fn exerciseSetAddAndRemove(stdout: mut PrintStream) {
    var numbers = MapSet.newHashSet::<U64>(PolynomialRollingHash.default())
    stdout.println(numbers.add(0).toString())
    stdout.println(numbers.add(0).toString())
    stdout.println(numbers.add(1).toString())
    stdout.println(numbers.add(1).toString())
    stdout.println(numbers.remove(0).toString())
    stdout.println(numbers.remove(0).toString())
    stdout.println(numbers.contains(0).toString())
    stdout.println(numbers.contains(1).toString())
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    var m = HashMap::<String, String>(PolynomialRollingHash.default())
    set m["flo"] = "2"
    set m["tobi"] = "5"
    stdout.println(lookup(m, "flo"))
    stdout.println(lookup(m, "tobi"))
    stdout.println(lookup(m, "nobody"))

    set m["flo"] = "3"
    stdout.println(lookup(m, "flo"))
    stdout.println(m.size.toString())

    stdout.println(m.contains("tobi").toString())
    stdout.println(m.remove("tobi") ?: "<none>")
    stdout.println(m.contains("tobi").toString())
    stdout.println(m.remove("tobi") ?: "<none>")
    stdout.println(m.size.toString())

    var i: UWord = 0
    while i < 200 {
        set m["k" + i.toString()] = i.toString()
        set i += 1
    }
    stdout.println(m.size.toString())
    stdout.println(lookup(m, "k0"))
    stdout.println(lookup(m, "k123"))
    stdout.println(lookup(m, "k199"))
    stdout.println(lookup(m, "k200"))
    stdout.println(lookup(m, "flo"))

    foreach codepoint in "aä€😀" {
        stdout.println(codepoint.toString())
    }

    exerciseIteration(stdout)
    exerciseNumericKeys(stdout)
    exerciseSetIteration(stdout)
    exerciseSetAddAndRemove(stdout)
}
