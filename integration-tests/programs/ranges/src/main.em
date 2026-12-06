package ranges

import emerge.platform.World
import emerge.platform.panic
import emerge.std.io.{StandardOut, PrintStream}
import emerge.core.range.Iterable
import emerge.core.safemath.plusModulo

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    testS8(stdout)
    testU8(stdout)
    testS16(stdout)
    testU16(stdout)
    testS32(stdout)
    testU32(stdout)
    testS64(stdout)
    testU64(stdout)
    testSWord(stdout)
    testUWord(stdout)
}

fn testS8(stdout: mut PrintStream) {
    lo = S8.min()
    hi = S8.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=hi) == 256, "S8: count of all values")
    assert((lo..=hi).size == count(lo..=hi), "S8: size of all values")
    assert(count(lo..<hi) == (lo..=hi).size - 1, "S8: count of all values but max")
    assert(count(lo..=loPlus2) == 3, "S8: count at min")
    assert(count(hiMinus2..=hi) == 3, "S8: count at max")
    assert((hiMinus2..=hi).size == 3, "S8: size at max")
    assert(count(hiMinus2..<hi) == 2, "S8: exclusive count at max")
    assert(count(lo..<lo) == 0, "S8: exclusive empty at min")
    assert((lo..<lo).size == 0, "S8: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "S8: single max")
    assert(count(lo..=lo) == 1, "S8: single min")
    assert(count(hi..=lo) == 0, "S8: reversed")
    assert((hi..=lo).size == 0, "S8: reversed size")

    var sum: S8 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "S8: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "S8: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "S8: getAtIndex(2)")
    assert(r.contains(lo), "S8: contains start")
    assert(r.contains(loPlus2), "S8: contains end")
    assert(not r.contains(loPlus2 + 1), "S8: not contains beyond end")
    assert(r.front == lo, "S8: front")
    assert(r.back == loPlus2, "S8: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "S8: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "S8: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "S8: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "S8: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "S8: popBack")
    assert(backwards.size == 2, "S8: size after popBack")

    minusOne: S8 = -1
    one: S8 = 1
    aroundZero = minusOne..=one
    assert(aroundZero.size == 3, "S8: size around zero")
    assert(aroundZero.getAtIndex(1) == 0, "S8: getAtIndex around zero")
    assert(count(minusOne..<one) == 2, "S8: exclusive count around zero")

    // a range of literals takes the type of the needle
    assert(minusOne in -5..=5, "S8: in literal range around zero")
    assert(not (one in -5..<1), "S8: not in exclusive literal range")
    assert(not (lo in -5..=5), "S8: min not in literal range")
    assert(hi in 0..=127, "S8: max in literal range")

    stdout.println("S8 ok")
}

fn testU8(stdout: mut PrintStream) {
    lo = U8.min()
    hi = U8.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=hi) == 256, "U8: count of all values")
    assert((lo..=hi).size == count(lo..=hi), "U8: size of all values")
    assert(count(lo..<hi) == (lo..=hi).size - 1, "U8: count of all values but max")
    assert(count(lo..=loPlus2) == 3, "U8: count at min")
    assert(count(hiMinus2..=hi) == 3, "U8: count at max")
    assert((hiMinus2..=hi).size == 3, "U8: size at max")
    assert(count(hiMinus2..<hi) == 2, "U8: exclusive count at max")
    assert(count(lo..<lo) == 0, "U8: exclusive empty at min")
    assert((lo..<lo).size == 0, "U8: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "U8: single max")
    assert(count(lo..=lo) == 1, "U8: single min")
    assert(count(hi..=lo) == 0, "U8: reversed")
    assert((hi..=lo).size == 0, "U8: reversed size")

    var sum: U8 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "U8: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "U8: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "U8: getAtIndex(2)")
    assert(r.contains(lo), "U8: contains start")
    assert(r.contains(loPlus2), "U8: contains end")
    assert(not r.contains(loPlus2 + 1), "U8: not contains beyond end")
    assert(r.front == lo, "U8: front")
    assert(r.back == loPlus2, "U8: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "U8: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "U8: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "U8: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "U8: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "U8: popBack")
    assert(backwards.size == 2, "U8: size after popBack")

    stdout.println("U8 ok")
}

fn testS16(stdout: mut PrintStream) {
    lo = S16.min()
    hi = S16.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=hi) == 65536, "S16: count of all values")
    assert((lo..=hi).size == count(lo..=hi), "S16: size of all values")
    assert(count(lo..<hi) == (lo..=hi).size - 1, "S16: count of all values but max")
    assert(count(lo..=loPlus2) == 3, "S16: count at min")
    assert(count(hiMinus2..=hi) == 3, "S16: count at max")
    assert((hiMinus2..=hi).size == 3, "S16: size at max")
    assert(count(hiMinus2..<hi) == 2, "S16: exclusive count at max")
    assert(count(lo..<lo) == 0, "S16: exclusive empty at min")
    assert((lo..<lo).size == 0, "S16: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "S16: single max")
    assert(count(lo..=lo) == 1, "S16: single min")
    assert(count(hi..=lo) == 0, "S16: reversed")
    assert((hi..=lo).size == 0, "S16: reversed size")

    var sum: S16 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "S16: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "S16: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "S16: getAtIndex(2)")
    assert(r.contains(lo), "S16: contains start")
    assert(r.contains(loPlus2), "S16: contains end")
    assert(not r.contains(loPlus2 + 1), "S16: not contains beyond end")
    assert(r.front == lo, "S16: front")
    assert(r.back == loPlus2, "S16: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "S16: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "S16: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "S16: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "S16: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "S16: popBack")
    assert(backwards.size == 2, "S16: size after popBack")

    minusOne: S16 = -1
    one: S16 = 1
    aroundZero = minusOne..=one
    assert(aroundZero.size == 3, "S16: size around zero")
    assert(aroundZero.getAtIndex(1) == 0, "S16: getAtIndex around zero")
    assert(count(minusOne..<one) == 2, "S16: exclusive count around zero")

    // a range of literals takes the type of the needle
    assert(minusOne in -5..=5, "S16: in literal range around zero")
    assert(not (one in -5..<1), "S16: not in exclusive literal range")
    assert(not (lo in -5..=5), "S16: min not in literal range")
    assert(hi in 0..=32767, "S16: max in literal range")

    stdout.println("S16 ok")
}

fn testU16(stdout: mut PrintStream) {
    lo = U16.min()
    hi = U16.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=hi) == 65536, "U16: count of all values")
    assert((lo..=hi).size == count(lo..=hi), "U16: size of all values")
    assert(count(lo..<hi) == (lo..=hi).size - 1, "U16: count of all values but max")
    assert(count(lo..=loPlus2) == 3, "U16: count at min")
    assert(count(hiMinus2..=hi) == 3, "U16: count at max")
    assert((hiMinus2..=hi).size == 3, "U16: size at max")
    assert(count(hiMinus2..<hi) == 2, "U16: exclusive count at max")
    assert(count(lo..<lo) == 0, "U16: exclusive empty at min")
    assert((lo..<lo).size == 0, "U16: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "U16: single max")
    assert(count(lo..=lo) == 1, "U16: single min")
    assert(count(hi..=lo) == 0, "U16: reversed")
    assert((hi..=lo).size == 0, "U16: reversed size")

    var sum: U16 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "U16: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "U16: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "U16: getAtIndex(2)")
    assert(r.contains(lo), "U16: contains start")
    assert(r.contains(loPlus2), "U16: contains end")
    assert(not r.contains(loPlus2 + 1), "U16: not contains beyond end")
    assert(r.front == lo, "U16: front")
    assert(r.back == loPlus2, "U16: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "U16: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "U16: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "U16: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "U16: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "U16: popBack")
    assert(backwards.size == 2, "U16: size after popBack")

    stdout.println("U16 ok")
}

fn testS32(stdout: mut PrintStream) {
    lo = S32.min()
    hi = S32.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "S32: count at min")
    assert(count(hiMinus2..=hi) == 3, "S32: count at max")
    assert((hiMinus2..=hi).size == 3, "S32: size at max")
    assert(count(hiMinus2..<hi) == 2, "S32: exclusive count at max")
    assert(count(lo..<lo) == 0, "S32: exclusive empty at min")
    assert((lo..<lo).size == 0, "S32: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "S32: single max")
    assert(count(lo..=lo) == 1, "S32: single min")
    assert(count(hi..=lo) == 0, "S32: reversed")
    assert((hi..=lo).size == 0, "S32: reversed size")

    var sum: S32 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "S32: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "S32: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "S32: getAtIndex(2)")
    assert(r.contains(lo), "S32: contains start")
    assert(r.contains(loPlus2), "S32: contains end")
    assert(not r.contains(loPlus2 + 1), "S32: not contains beyond end")
    assert(r.front == lo, "S32: front")
    assert(r.back == loPlus2, "S32: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "S32: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "S32: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "S32: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "S32: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "S32: popBack")
    assert(backwards.size == 2, "S32: size after popBack")

    minusOne: S32 = -1
    one: S32 = 1
    aroundZero = minusOne..=one
    assert(aroundZero.size == 3, "S32: size around zero")
    assert(aroundZero.getAtIndex(1) == 0, "S32: getAtIndex around zero")
    assert(count(minusOne..<one) == 2, "S32: exclusive count around zero")

    stdout.println("S32 ok")
}

fn testU32(stdout: mut PrintStream) {
    lo = U32.min()
    hi = U32.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "U32: count at min")
    assert(count(hiMinus2..=hi) == 3, "U32: count at max")
    assert((hiMinus2..=hi).size == 3, "U32: size at max")
    assert(count(hiMinus2..<hi) == 2, "U32: exclusive count at max")
    assert(count(lo..<lo) == 0, "U32: exclusive empty at min")
    assert((lo..<lo).size == 0, "U32: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "U32: single max")
    assert(count(lo..=lo) == 1, "U32: single min")
    assert(count(hi..=lo) == 0, "U32: reversed")
    assert((hi..=lo).size == 0, "U32: reversed size")

    var sum: U32 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "U32: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "U32: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "U32: getAtIndex(2)")
    assert(r.contains(lo), "U32: contains start")
    assert(r.contains(loPlus2), "U32: contains end")
    assert(not r.contains(loPlus2 + 1), "U32: not contains beyond end")
    assert(r.front == lo, "U32: front")
    assert(r.back == loPlus2, "U32: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "U32: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "U32: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "U32: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "U32: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "U32: popBack")
    assert(backwards.size == 2, "U32: size after popBack")

    stdout.println("U32 ok")
}

fn testS64(stdout: mut PrintStream) {
    lo = S64.min()
    hi = S64.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "S64: count at min")
    assert(count(hiMinus2..=hi) == 3, "S64: count at max")
    assert((hiMinus2..=hi).size == 3, "S64: size at max")
    assert(count(hiMinus2..<hi) == 2, "S64: exclusive count at max")
    assert(count(lo..<lo) == 0, "S64: exclusive empty at min")
    assert((lo..<lo).size == 0, "S64: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "S64: single max")
    assert(count(lo..=lo) == 1, "S64: single min")
    assert(count(hi..=lo) == 0, "S64: reversed")
    assert((hi..=lo).size == 0, "S64: reversed size")

    var sum: S64 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "S64: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "S64: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "S64: getAtIndex(2)")
    assert(r.contains(lo), "S64: contains start")
    assert(r.contains(loPlus2), "S64: contains end")
    assert(not r.contains(loPlus2 + 1), "S64: not contains beyond end")
    assert(r.front == lo, "S64: front")
    assert(r.back == loPlus2, "S64: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "S64: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "S64: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "S64: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "S64: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "S64: popBack")
    assert(backwards.size == 2, "S64: size after popBack")

    minusOne: S64 = -1
    one: S64 = 1
    aroundZero = minusOne..=one
    assert(aroundZero.size == 3, "S64: size around zero")
    assert(aroundZero.getAtIndex(1) == 0, "S64: getAtIndex around zero")
    assert(count(minusOne..<one) == 2, "S64: exclusive count around zero")

    stdout.println("S64 ok")
}

fn testU64(stdout: mut PrintStream) {
    lo = U64.min()
    hi = U64.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "U64: count at min")
    assert(count(hiMinus2..=hi) == 3, "U64: count at max")
    assert((hiMinus2..=hi).size == 3, "U64: size at max")
    assert(count(hiMinus2..<hi) == 2, "U64: exclusive count at max")
    assert(count(lo..<lo) == 0, "U64: exclusive empty at min")
    assert((lo..<lo).size == 0, "U64: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "U64: single max")
    assert(count(lo..=lo) == 1, "U64: single min")
    assert(count(hi..=lo) == 0, "U64: reversed")
    assert((hi..=lo).size == 0, "U64: reversed size")

    var sum: U64 = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "U64: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "U64: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "U64: getAtIndex(2)")
    assert(r.contains(lo), "U64: contains start")
    assert(r.contains(loPlus2), "U64: contains end")
    assert(not r.contains(loPlus2 + 1), "U64: not contains beyond end")
    assert(r.front == lo, "U64: front")
    assert(r.back == loPlus2, "U64: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "U64: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "U64: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "U64: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "U64: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "U64: popBack")
    assert(backwards.size == 2, "U64: size after popBack")

    stdout.println("U64 ok")
}

fn testSWord(stdout: mut PrintStream) {
    lo = SWord.min()
    hi = SWord.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "SWord: count at min")
    assert(count(hiMinus2..=hi) == 3, "SWord: count at max")
    assert((hiMinus2..=hi).size == 3, "SWord: size at max")
    assert(count(hiMinus2..<hi) == 2, "SWord: exclusive count at max")
    assert(count(lo..<lo) == 0, "SWord: exclusive empty at min")
    assert((lo..<lo).size == 0, "SWord: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "SWord: single max")
    assert(count(lo..=lo) == 1, "SWord: single min")
    assert(count(hi..=lo) == 0, "SWord: reversed")
    assert((hi..=lo).size == 0, "SWord: reversed size")

    var sum: SWord = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "SWord: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "SWord: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "SWord: getAtIndex(2)")
    assert(r.contains(lo), "SWord: contains start")
    assert(r.contains(loPlus2), "SWord: contains end")
    assert(not r.contains(loPlus2 + 1), "SWord: not contains beyond end")
    assert(r.front == lo, "SWord: front")
    assert(r.back == loPlus2, "SWord: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "SWord: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "SWord: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "SWord: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "SWord: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "SWord: popBack")
    assert(backwards.size == 2, "SWord: size after popBack")

    minusOne: SWord = -1
    one: SWord = 1
    aroundZero = minusOne..=one
    assert(aroundZero.size == 3, "SWord: size around zero")
    assert(aroundZero.getAtIndex(1) == 0, "SWord: getAtIndex around zero")
    assert(count(minusOne..<one) == 2, "SWord: exclusive count around zero")

    stdout.println("SWord ok")
}

fn testUWord(stdout: mut PrintStream) {
    lo = UWord.min()
    hi = UWord.max()
    loPlus2 = lo + 2
    hiMinus2 = hi - 2
    assert(count(lo..=loPlus2) == 3, "UWord: count at min")
    assert(count(hiMinus2..=hi) == 3, "UWord: count at max")
    assert((hiMinus2..=hi).size == 3, "UWord: size at max")
    assert(count(hiMinus2..<hi) == 2, "UWord: exclusive count at max")
    assert(count(lo..<lo) == 0, "UWord: exclusive empty at min")
    assert((lo..<lo).size == 0, "UWord: exclusive empty size at min")
    assert(count(hi..=hi) == 1, "UWord: single max")
    assert(count(lo..=lo) == 1, "UWord: single min")
    assert(count(hi..=lo) == 0, "UWord: reversed")
    assert((hi..=lo).size == 0, "UWord: reversed size")

    var sum: UWord = 0
    foreach x in hiMinus2..=hi {
        set sum = sum.plusModulo(x)
    }
    assert(sum == hiMinus2.plusModulo(hiMinus2 + 1).plusModulo(hi), "UWord: sum at max")

    r = lo..=loPlus2
    assert(r.getAtIndex(0) == lo, "UWord: getAtIndex(0)")
    assert(r.getAtIndex(2) == loPlus2, "UWord: getAtIndex(2)")
    assert(r.contains(lo), "UWord: contains start")
    assert(r.contains(loPlus2), "UWord: contains end")
    assert(not r.contains(loPlus2 + 1), "UWord: not contains beyond end")
    assert(r.front == lo, "UWord: front")
    assert(r.back == loPlus2, "UWord: back")

    atMin: mut _ = lo..=lo
    atMin.popBack()
    assert(atMin.size == 0, "UWord: popBack at min")
    atMin.popBack()
    assert(atMin.size == 0, "UWord: popBack when empty")

    atMax: mut _ = hi..=hi
    atMax.popFront()
    assert(atMax.size == 0, "UWord: popFront at max")
    atMax.popFront()
    assert(atMax.size == 0, "UWord: popFront when empty")

    backwards: mut _ = hiMinus2..=hi
    backwards.popBack()
    assert(backwards.back == hi - 1, "UWord: popBack")
    assert(backwards.size == 2, "UWord: size after popBack")

    stdout.println("UWord ok")
}

fn count(r: read Iterable<out Any>) -> UWord {
    var n: UWord = 0
    foreach _ in r {
        set n = n + 1
    }
    return n
}

private fn assert(v: Bool, message: String) {
    if not v {
        panic(message)
    }
}
