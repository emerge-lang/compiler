package lists

import emerge.platform.{World, panic}
import emerge.std.io.StandardOut
import emerge.std.collections.*
import emerge.std.io.PrintStream
import emerge.core.range.{FiniteRange, EmptyRangeException}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    testListImpl(ArrayList::<S32>())
    stdout.println("tested ArrayList")

    testListImpl(LinkedList::<S32>())
    stdout.println("tested LinkedList")

    testRemoveFromFullArrayList()
    stdout.println("tested removing from a full ArrayList")

    testCollecting()
    stdout.println("tested collecting ranges")
}

fn testListImpl(l: own List<S32>) {
    assertListEquals(l, [])

    l.append(1)
    l.append(2)
    assertListEquals(l, [1, 2])

    l.prepend(5)
    assertListEquals(l, [5, 1, 2])

    l.append(6)
    assertListEquals(l, [5, 1, 2, 6])

    l.insertBeforeIndex(2, 10)
    assertListEquals(l, [5, 1, 10, 2, 6])

    assertEquals(l[2], 10)
    set l[2] = 15
    assertEquals(l[2], 15)

    l.removeAtIndex(3)

    assertListEquals(l, [5, 1, 15, 6])
}

fn assertListEquals(list: List<S32>, expected: Array<S32>) {
    if list.size != expected.size {
        panic("List has length " + list.size.toString() + ", expected " + expected.size.toString())
    }

    var index = 0 as UWord
    foreach element in list {
        if element != expected[index] {
            panic("Mismatch at index " + index.toString() + "; expected " + expected[index].toString() + " but got " + element.toString())
        }
        set index = index + 1
    }
}

fn assertEquals(value: S32, expected: S32) {
    if value != expected {
        panic("Expected " + expected.toString() + " but got " + value.toString())
    }
}

fn testRemoveFromFullArrayList() {
    // twice: with the initial capacity, and with a given one
    l: mut _ = ArrayList::<S32>()
    foreach n in (0 as S32)..<20 {
        l.append(n)
    }
    assertEquals(l.removeAtIndex(19), 19)
    assertEquals(l.removeAtIndex(0), 0)
    assertEquals(l[17], 18)

    small: mut _ = ArrayList.withCapacity::<S32>(2)
    small.append(1)
    small.append(2)
    small.removeAtIndex(1)
    assertListEquals(small, [1])

    empty: mut _ = ArrayList.withCapacity::<S32>(0)
    empty.append(1)
    empty.append(2)
    empty.append(3)
    assertListEquals(empty, [1, 2, 3])
}

// its size isn't known
class Countdown : FiniteRange<S32> {
    private var current: S32 = init

    override get fn front(self) -> S32 = if (self.current > 0) self.current else throw EmptyRangeException()
    override fn popFront(self: mut _) {
        if self.current > 0 {
            set self.current = self.current - 1
        }
    }
}

class Box {
    var value: S32 = init
}

fn testCollecting() {
    sized: mut _ = ((1 as S32)..=3).collectToList()
    assertListEquals(sized, [1, 2, 3])
    sized.removeAtIndex(2)
    sized.append(4)
    sized.append(5)
    assertListEquals(sized, [1, 2, 4, 5])

    unsized: mut _ = Countdown(3).collectToList()
    unsized.append(0)
    assertListEquals(unsized, [3, 2, 1, 0])

    empty: mut _ = ((1 as S32)..<1).collectToList()
    assertListEquals(empty, [])
    empty.append(1)
    assertListEquals(empty, [1])

    range: mut _ = (1 as S32)..=5
    range.popFront()
    assertListEquals(range.collectToList(), [2, 3, 4, 5])
    assertListEquals(range.collectToList(), [])

    // the result can be frozen
    frozen: const List<S32> = ((1 as S32)..=2).collectToList()
    assertListEquals(frozen, [1, 2])

    boxes: mut Array<mut Box> = [Box(1), Box(2)]
    collected: mut _ = boxes.asRange().collectToMutList()
    set collected[1].value = 7
    assertEquals(boxes[1].value, 7)
}
