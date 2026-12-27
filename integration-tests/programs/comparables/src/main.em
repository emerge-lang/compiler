package comparables

import emerge.core.range.{EmptyRangeException, Interval}
import emerge.platform.World
import emerge.platform.panic
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    coerceS8()
    coerceS16()
    coerceS32()
    coerceS64()
    coerceSWord()
    coerceU8()
    coerceU16()
    coerceU32()
    coerceU64()
    coerceUWord()
    comparisons()
    ownComparable()

    assert((9 as S32).coerceIn((3 as S32)..<5) == 4)
    try {
        (5 as S32).coerceIn((4 as S32)..=3)
        stdout.println("BUG: coerced into an empty range")
    } catch e {
        if e is EmptyRangeException {
            stdout.println("coerceIn(4..=3): EmptyRangeException")
        } else {
            throw e
        }
    }

    stdout.println("done")
}

private fn coerceS8() {
    assert((-5 as S8).coerceAtLeast(-3 as S8) == -3)
    assert((-3 as S8).coerceAtLeast(-3 as S8) == -3)
    assert(( 5 as S8).coerceAtLeast(-3 as S8) == 5)
    assert(( 5 as S8).coerceAtMost(-3 as S8) == -3)
    assert((-3 as S8).coerceAtMost(-3 as S8) == -3)
    assert((-5 as S8).coerceAtMost(-3 as S8) == -5)
    assert((-5 as S8).coerceIn((-3 as S8)..=4) == -3)
    assert(( 0 as S8).coerceIn((-3 as S8)..=4) == 0)
    assert(( 5 as S8).coerceIn((-3 as S8)..=4) == 4)
    assert(( 5 as S8).coerceIn((2 as S8)..=2) == 2)
    assert(S8.min().coerceAtLeast(S8.max()) == S8.max())
    assert(S8.max().coerceAtMost(S8.min()) == S8.min())
}

private fn coerceS16() {
    assert((-5 as S16).coerceAtLeast(-3 as S16) == -3)
    assert((-3 as S16).coerceAtLeast(-3 as S16) == -3)
    assert(( 5 as S16).coerceAtLeast(-3 as S16) == 5)
    assert(( 5 as S16).coerceAtMost(-3 as S16) == -3)
    assert((-3 as S16).coerceAtMost(-3 as S16) == -3)
    assert((-5 as S16).coerceAtMost(-3 as S16) == -5)
    assert((-5 as S16).coerceIn((-3 as S16)..=4) == -3)
    assert(( 0 as S16).coerceIn((-3 as S16)..=4) == 0)
    assert(( 5 as S16).coerceIn((-3 as S16)..=4) == 4)
    assert(( 5 as S16).coerceIn((2 as S16)..=2) == 2)
    assert(S16.min().coerceAtLeast(S16.max()) == S16.max())
    assert(S16.max().coerceAtMost(S16.min()) == S16.min())
}

private fn coerceS32() {
    assert((-5 as S32).coerceAtLeast(-3 as S32) == -3)
    assert((-3 as S32).coerceAtLeast(-3 as S32) == -3)
    assert(( 5 as S32).coerceAtLeast(-3 as S32) == 5)
    assert(( 5 as S32).coerceAtMost(-3 as S32) == -3)
    assert((-3 as S32).coerceAtMost(-3 as S32) == -3)
    assert((-5 as S32).coerceAtMost(-3 as S32) == -5)
    assert((-5 as S32).coerceIn((-3 as S32)..=4) == -3)
    assert(( 0 as S32).coerceIn((-3 as S32)..=4) == 0)
    assert(( 5 as S32).coerceIn((-3 as S32)..=4) == 4)
    assert(( 5 as S32).coerceIn((2 as S32)..=2) == 2)
    assert(S32.min().coerceAtLeast(S32.max()) == S32.max())
    assert(S32.max().coerceAtMost(S32.min()) == S32.min())
}

private fn coerceS64() {
    assert((-5 as S64).coerceAtLeast(-3 as S64) == -3)
    assert((-3 as S64).coerceAtLeast(-3 as S64) == -3)
    assert(( 5 as S64).coerceAtLeast(-3 as S64) == 5)
    assert(( 5 as S64).coerceAtMost(-3 as S64) == -3)
    assert((-3 as S64).coerceAtMost(-3 as S64) == -3)
    assert((-5 as S64).coerceAtMost(-3 as S64) == -5)
    assert((-5 as S64).coerceIn((-3 as S64)..=4) == -3)
    assert(( 0 as S64).coerceIn((-3 as S64)..=4) == 0)
    assert(( 5 as S64).coerceIn((-3 as S64)..=4) == 4)
    assert(( 5 as S64).coerceIn((2 as S64)..=2) == 2)
    assert(S64.min().coerceAtLeast(S64.max()) == S64.max())
    assert(S64.max().coerceAtMost(S64.min()) == S64.min())
}

private fn coerceSWord() {
    assert((-5 as SWord).coerceAtLeast(-3 as SWord) == -3)
    assert((-3 as SWord).coerceAtLeast(-3 as SWord) == -3)
    assert(( 5 as SWord).coerceAtLeast(-3 as SWord) == 5)
    assert(( 5 as SWord).coerceAtMost(-3 as SWord) == -3)
    assert((-3 as SWord).coerceAtMost(-3 as SWord) == -3)
    assert((-5 as SWord).coerceAtMost(-3 as SWord) == -5)
    assert((-5 as SWord).coerceIn((-3 as SWord)..=4) == -3)
    assert(( 0 as SWord).coerceIn((-3 as SWord)..=4) == 0)
    assert(( 5 as SWord).coerceIn((-3 as SWord)..=4) == 4)
    assert(( 5 as SWord).coerceIn((2 as SWord)..=2) == 2)
    assert(SWord.min().coerceAtLeast(SWord.max()) == SWord.max())
    assert(SWord.max().coerceAtMost(SWord.min()) == SWord.min())
}

private fn coerceU8() {
    assert(( 2 as U8).coerceAtLeast(3 as U8) == 3)
    assert(( 3 as U8).coerceAtLeast(3 as U8) == 3)
    assert(( 5 as U8).coerceAtLeast(3 as U8) == 5)
    assert(( 5 as U8).coerceAtMost(3 as U8) == 3)
    assert(( 3 as U8).coerceAtMost(3 as U8) == 3)
    assert(( 2 as U8).coerceAtMost(3 as U8) == 2)
    assert(( 2 as U8).coerceIn((3 as U8)..=5) == 3)
    assert(( 4 as U8).coerceIn((3 as U8)..=5) == 4)
    assert(( 6 as U8).coerceIn((3 as U8)..=5) == 5)
    assert(( 5 as U8).coerceIn((2 as U8)..=2) == 2)
    assert(U8.min().coerceAtLeast(U8.max()) == U8.max())
    assert(U8.max().coerceAtMost(U8.min()) == U8.min())
}

private fn coerceU16() {
    assert(( 2 as U16).coerceAtLeast(3 as U16) == 3)
    assert(( 3 as U16).coerceAtLeast(3 as U16) == 3)
    assert(( 5 as U16).coerceAtLeast(3 as U16) == 5)
    assert(( 5 as U16).coerceAtMost(3 as U16) == 3)
    assert(( 3 as U16).coerceAtMost(3 as U16) == 3)
    assert(( 2 as U16).coerceAtMost(3 as U16) == 2)
    assert(( 2 as U16).coerceIn((3 as U16)..=5) == 3)
    assert(( 4 as U16).coerceIn((3 as U16)..=5) == 4)
    assert(( 6 as U16).coerceIn((3 as U16)..=5) == 5)
    assert(( 5 as U16).coerceIn((2 as U16)..=2) == 2)
    assert(U16.min().coerceAtLeast(U16.max()) == U16.max())
    assert(U16.max().coerceAtMost(U16.min()) == U16.min())
}

private fn coerceU32() {
    assert(( 2 as U32).coerceAtLeast(3 as U32) == 3)
    assert(( 3 as U32).coerceAtLeast(3 as U32) == 3)
    assert(( 5 as U32).coerceAtLeast(3 as U32) == 5)
    assert(( 5 as U32).coerceAtMost(3 as U32) == 3)
    assert(( 3 as U32).coerceAtMost(3 as U32) == 3)
    assert(( 2 as U32).coerceAtMost(3 as U32) == 2)
    assert(( 2 as U32).coerceIn((3 as U32)..=5) == 3)
    assert(( 4 as U32).coerceIn((3 as U32)..=5) == 4)
    assert(( 6 as U32).coerceIn((3 as U32)..=5) == 5)
    assert(( 5 as U32).coerceIn((2 as U32)..=2) == 2)
    assert(U32.min().coerceAtLeast(U32.max()) == U32.max())
    assert(U32.max().coerceAtMost(U32.min()) == U32.min())
}

private fn coerceU64() {
    assert(( 2 as U64).coerceAtLeast(3 as U64) == 3)
    assert(( 3 as U64).coerceAtLeast(3 as U64) == 3)
    assert(( 5 as U64).coerceAtLeast(3 as U64) == 5)
    assert(( 5 as U64).coerceAtMost(3 as U64) == 3)
    assert(( 3 as U64).coerceAtMost(3 as U64) == 3)
    assert(( 2 as U64).coerceAtMost(3 as U64) == 2)
    assert(( 2 as U64).coerceIn((3 as U64)..=5) == 3)
    assert(( 4 as U64).coerceIn((3 as U64)..=5) == 4)
    assert(( 6 as U64).coerceIn((3 as U64)..=5) == 5)
    assert(( 5 as U64).coerceIn((2 as U64)..=2) == 2)
    assert(U64.min().coerceAtLeast(U64.max()) == U64.max())
    assert(U64.max().coerceAtMost(U64.min()) == U64.min())
}

private fn coerceUWord() {
    assert(( 2 as UWord).coerceAtLeast(3 as UWord) == 3)
    assert(( 3 as UWord).coerceAtLeast(3 as UWord) == 3)
    assert(( 5 as UWord).coerceAtLeast(3 as UWord) == 5)
    assert(( 5 as UWord).coerceAtMost(3 as UWord) == 3)
    assert(( 3 as UWord).coerceAtMost(3 as UWord) == 3)
    assert(( 2 as UWord).coerceAtMost(3 as UWord) == 2)
    assert(( 2 as UWord).coerceIn((3 as UWord)..=5) == 3)
    assert(( 4 as UWord).coerceIn((3 as UWord)..=5) == 4)
    assert(( 6 as UWord).coerceIn((3 as UWord)..=5) == 5)
    assert(( 5 as UWord).coerceIn((2 as UWord)..=2) == 2)
    assert(UWord.min().coerceAtLeast(UWord.max()) == UWord.max())
    assert(UWord.max().coerceAtMost(UWord.min()) == UWord.min())
}

private fn comparisons() {
    // the sign bit makes no difference to unsigned numbers, and the difference of two numbers may overflow
    assert((200 as U8) > (100 as U8))
    assert(S64.min() < S64.max())
    assert(U64.max() > U64.min())
    assert(isLess(S8.min(), S8.max()))
    assert(isLess(1 as U8, 200 as U8))
    assert(isLess(1 as U64, U64.max()))
    assert(not isLess(2 as SWord, 2 as SWord))
}

// an interval of something that cannot be enumerated
private fn ownComparable() {
    old = Version(1, 9)
    new = Version(2, 0)
    assert(old < new and new >= old and not (old > new))
    assert(old.coerceAtLeast(new).major == 2)
    assert(old.coerceAtMost(new).major == 1)
    assert(Version(3, 1).coerceIn(VersionInterval(old, new)).major == 2)
    assert(Version(1, 10).coerceIn(VersionInterval(old, new)).minor == 10)
}

private fn isLess<T : Comparable<T>>(a: T, b: T) -> Bool = a < b

class Version : const Comparable<Version> {
    major: U32 = init
    minor: U32 = init

    export override operator fn compareTo(self, borrow other: read Version) -> S8 {
        byMajor = self.major.compareTo(other.major)
        return if (byMajor == 0) self.minor.compareTo(other.minor) else byMajor
    }
}

class VersionInterval : Interval<Version> {
    private _start: Version = init
    private _endInclusive: Version = init

    export override get fn start(self) -> Version = self._start
    export override get fn endInclusive(self) -> Version = self._endInclusive
    export override operator fn contains(self, value: Version) -> Bool = value >= self._start and value <= self._endInclusive
}

private fn assert(v: Bool) {
    if not v {
        panic("Assertion failed")
    }
}
