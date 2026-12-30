package conversionsAsFloatTooBig

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // U64.max() rounds to 2^64, which is above the maximum of S64
    stdout.println("converting 2 to the 64 to S64 fails")
    value = U64.max().toF64Lossy().asS64()
    stdout.println("BUG: got " + value.toString())
}
