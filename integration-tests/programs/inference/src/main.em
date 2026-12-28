package inference

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.std.collections.ArrayList
import emerge.std.collections.HashMap

class Box<T> {
    var value: T = init
}

fn second<X>(a: X, b: X) -> X = b

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // numeric literals take the type inferred for the type parameter
    size: UWord = 2
    stdout.println("coerceAtLeast: " + size.coerceAtLeast(3).toString())
    negative: S64 = -10
    stdout.println("coerceAtLeast negative: " + negative.coerceAtLeast(-3).toString())
    byte: U8 = 1
    stdout.println("second: " + second(byte, 255).toString())
    big: U64 = second(1, 5000000000)
    stdout.println("second, from the expected type: " + big.toString())

    // the type arguments come from the expected type
    var lists: mut ArrayList<mut ArrayList<String>> = ArrayList()
    lists.append(ArrayList())
    lists[0].append("nested")
    stdout.println("nested list: " + lists[0][0])
    set lists = ArrayList()
    stdout.println("nested list, set: " + lists.size.toString())

    foos: mut Array<mut Box<String>?> = Array.new(2, null)
    set foos[1] = Box("in an array")
    stdout.println("array of null: " + (foos[1]?.value ?: "null") + ", " + (foos[0]?.value ?: "null"))

    box: mut Box<Printable> = Box(1 as S32)
    stdout.println("box: " + box.value.printToString())
    set box.value = 42 as U8
    stdout.println("box, set: " + box.value.printToString())
}
