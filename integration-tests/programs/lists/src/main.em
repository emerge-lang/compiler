package lists

import emerge.platform.{World, panic}
import emerge.std.io.StandardOut
import emerge.std.collections.*
import emerge.std.io.PrintStream

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    testListImpl(ArrayList::<S32>())
    stdout.println("tested ArrayList")

    testListImpl(LinkedList::<S32>())
    stdout.println("tested LinkedList")

    testRemoveFromFullArrayList()
    stdout.println("tested removing from a full ArrayList")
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
    l: mut _ = ArrayList::<S32>()
    foreach n in (0 as S32)..<20 {
        l.append(n)
    }
    assertEquals(l.removeAtIndex(19), 19)
    assertEquals(l.removeAtIndex(0), 0)
    assertEquals(l[17], 18)
}
