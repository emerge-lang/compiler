package conversionsAsNegative

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // a negative value never fits an unsigned type
    stdout.println("converting -1 to U16 fails")
    value = (-1 as S16).asU16()
    stdout.println("BUG: got " + value.toString())
}
