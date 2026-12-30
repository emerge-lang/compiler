package conversionsAsAboveMax

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // 256 is above the maximum of U8
    stdout.println("converting 256 to U8 fails")
    value = (256 as U16).asU8()
    stdout.println("BUG: got " + value.toString())
}
