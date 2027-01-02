package stringtemplates

import emerge.std.io.{StandardOut, PrintStream}
import emerge.std.collections.ArrayList
import emerge.platform.World

class Custom : Printable {
    export override fn printTo(self, borrow stream: mut PrintStream) {
        stream.put("<custom>")
    }
}

class Exploding : Printable {
    export override fn printTo(self, borrow stream: mut PrintStream) {
        throw NumberFormatException("expected test exception")
    }
}

fn next(borrow log: mut ArrayList<String>, value: S32) -> S32 {
    log.append(value.toString())
    return value
}

fn evaluationOrder(borrow stdout: mut PrintStream) {
    log: mut _ = ArrayList::<String>()
    result = "\{next(log, 1)}-\{next(log, 2)}-\{next(log, 3)}"
    stdout.println("order \{result}: \{log[0]},\{log[1]},\{log[2]}")
}

fn exceptionOrder(borrow stdout: mut PrintStream) {
    log: mut _ = ArrayList::<String>()
    try {
        ignored = "\{next(log, 1)}\{Exploding()}\{next(log, 2)}"
    } catch e {
        stdout.println("caught \{log[0]} count \{log.size}")
    }
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    name = "world"
    count = 42

    stdout.println("Hello \{name}! \{count} \{true}")
    stdout.println("\{name}")
    stdout.println("a\{1}b\{2}c")
    stdout.println("\{1}\{2}")
    stdout.println("custom \{Custom()}")
    stdout.println("nested \{ "inner \{count}" }")
    stdout.println("braces \{if true { "yes"; } else { "no"; }}")
    stdout.println("escaped \\{name}")
    stdout.println("literal { braces }")

    text = "ä\{name}😀"
    stdout.println("unicode \{text} size \{text.size} bytes \{text.utf8Data.size}")

    evaluationOrder(stdout)
    exceptionOrder(stdout)
}
