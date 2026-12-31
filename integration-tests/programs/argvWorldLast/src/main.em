package argvWorldLast

import emerge.platform.World
import emerge.std.io.StandardOut

fn main(args: const Array<OsString>, world: mut World) {
    stdout = StandardOut.take(world)!!
    stdout.println("world last")
    stdout.println((args.size == 4).toString())
    foreach index in 1..<args.size {
        stdout.println(args[index].toString())
    }
}
