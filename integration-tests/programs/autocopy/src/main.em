package autocopy

import emerge.platform.World
import emerge.std.io.PrintStream
import emerge.std.io.StandardOut

private fn consume(capture value: S8) -> S8 = value
private fn relay(borrow value: S8) -> S8 = consume(value)
private fn consume(capture value: U8) -> U8 = value
private fn relay(borrow value: U8) -> U8 = consume(value)
private fn consume(capture value: S16) -> S16 = value
private fn relay(borrow value: S16) -> S16 = consume(value)
private fn consume(capture value: U16) -> U16 = value
private fn relay(borrow value: U16) -> U16 = consume(value)
private fn consume(capture value: S32) -> S32 = value
private fn relay(borrow value: S32) -> S32 = consume(value)
private fn consume(capture value: U32) -> U32 = value
private fn relay(borrow value: U32) -> U32 = consume(value)
private fn consume(capture value: S64) -> S64 = value
private fn relay(borrow value: S64) -> S64 = consume(value)
private fn consume(capture value: U64) -> U64 = value
private fn relay(borrow value: U64) -> U64 = consume(value)
private fn consume(capture value: SWord) -> SWord = value
private fn relay(borrow value: SWord) -> SWord = consume(value)
private fn consume(capture value: UWord) -> UWord = value
private fn relay(borrow value: UWord) -> UWord = consume(value)
private fn consume(capture value: Bool) -> Bool = value
private fn relay(borrow value: Bool) -> Bool = consume(value)
private fn consume(capture value: F32) -> F32 = value
private fn relay(borrow value: F32) -> F32 = consume(value)
private fn consume(capture value: F64) -> F64 = value
private fn relay(borrow value: F64) -> F64 = consume(value)
private fn consume(capture value: String) -> String = value
private fn relay(borrow value: String) -> String = consume(value)

private fn consumeGeneric<T : Autocopy>(capture value: T) -> T = value
private fn relayGeneric<T : Autocopy>(borrow value: T) -> T = consumeGeneric(value)

class IndexBox : Autocopy {
    value: String = init

    export override fn copy(self) -> IndexBox = IndexBox(self.value)

    export operator fn getAtIndex(capture self, borrow index: UWord) -> UWord = self.value.size + index
}

class IndexHolder {
    box: IndexBox = init
}

private fn readIndexBox(borrow box: IndexBox, borrow index: UWord) -> UWord = box[index]
private fn readIndexMember(borrow holder: IndexHolder, borrow index: UWord) -> UWord = holder.box[index]
private fn readNestedIndex(borrow boxes: Array<IndexBox>, borrow index: UWord) -> UWord = boxes[0][index]

private fn nextIndex(borrow stream: mut PrintStream) -> UWord {
    stream.println("index")
    return 1
}

private fn readIndexWithSideEffect(borrow box: IndexBox, borrow stream: mut PrintStream) -> UWord = box[nextIndex(stream)]

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    stdout.println("S8=" + relay(-8 as S8).toString())
    stdout.println("U8=" + relay(8 as U8).toString())
    stdout.println("S16=" + relay(-16 as S16).toString())
    stdout.println("U16=" + relay(16 as U16).toString())
    stdout.println("S32=" + relay(-32 as S32).toString())
    stdout.println("U32=" + relay(32 as U32).toString())
    stdout.println("S64=" + relay(-64 as S64).toString())
    stdout.println("U64=" + relay(64 as U64).toString())
    stdout.println("SWord=" + relay(-11 as SWord).toString())
    stdout.println("UWord=" + relay(12 as UWord).toString())
    stdout.println("Bool=" + relay(true).toString())
    stdout.println("F32=" + relay((101 as S32).asF32()).toF64().asS32().toString())
    stdout.println("F64=" + relay((102 as S32).toF64()).asS32().toString())
    stdout.println("String=" + relay("direct"))
    stdout.println("generic S32=" + relayGeneric::<S32>(201).toString())
    stdout.println("generic F32=" + relayGeneric::<F32>((202 as S32).asF32()).toF64().asS32().toString())
    stdout.println("generic F64=" + relayGeneric::<F64>((203 as S32).toF64()).asS32().toString())
    stdout.println("generic Bool=" + relayGeneric::<Bool>(false).toString())
    stdout.println("generic String=" + relayGeneric::<String>("generic"))
    stdout.println("receiver direct=" + readIndexBox(IndexBox("abcd"), 1).toString())
    stdout.println("receiver member=" + readIndexMember(IndexHolder(IndexBox("abcde")), 1).toString())
    stdout.println("receiver nested=" + readNestedIndex([IndexBox("abcdef")], 1).toString())
    stdout.println("receiver sideEffect=" + readIndexWithSideEffect(IndexBox("abcdefg"), stdout).toString())
}
