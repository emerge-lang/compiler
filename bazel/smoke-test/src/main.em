package bazelsmoketest

import emerge.std.io.StandardOut
import emerge.platform.World

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    stdout.println("Hello from the bazel smoke test!")
}
