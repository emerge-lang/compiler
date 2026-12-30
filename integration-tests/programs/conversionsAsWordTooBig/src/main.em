package conversionsAsWordTooBig

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // on a 64-bit target, UWord is wider than U32
    stdout.println("converting 4294967296 as UWord to U32 fails on 64-bit targets")
    value = (4294967296 as U64).asUWord().asU32()
    stdout.println("BUG: got " + value.toString())
}
