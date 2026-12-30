package conversionsAsF32Precision

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // 16777217 is not exactly representable in F32
    stdout.println("converting 16777217 to F32 fails")
    value = (16777217 as U32).asF32()
    stdout.println("BUG: got " + value.asS64().toString())
}
