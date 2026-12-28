package bazelsmoketest

import emerge.std.io.StandardOut
import emerge.platform.World
import bazelsmoketestlib.greetingFrom

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    stdout.println(greetingFrom("the bazel smoke test"))
}
