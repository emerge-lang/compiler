package stacktraces

import emerge.std.io.StandardOut
import emerge.platform.StackTraceCollector
import emerge.platform.World
import emerge.platform.putSourceLocationTo
import emerge.std.coresupport.printTo

class Oops : Throwable {
    constructor {
        mixin ThrowableTrait("oops")
    }
}

class Thrower {
    fn throwFrom(self, n: S32) {
        throw Oops()
    }
}

fn callThrower(n: S32) {
    Thrower().throwFrom(n)
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // addresses without a source location
    putSourceLocationTo(0, stdout)
    stdout.putEndOfLine()
    putSourceLocationTo(UWord.max(), stdout)
    stdout.putEndOfLine()

    collector = StackTraceCollector.create(world)
    try {
        callThrower(1)
    } catch e {
        e.printTo(stdout, collector)
    }
}
