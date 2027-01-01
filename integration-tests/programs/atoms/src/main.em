package atoms

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.std.io.PrintStream
import emerge.core.hash.{HashState, PolynomialRollingHash, hashWith}

interface Named {
    fn name(self) -> String
}

atom Red : Named {
    override fn name(self) -> String = "red"
}

atom Green : Named {
    override fn name(self) -> String = "green"
}

atom Blue

// keeps its hash when renamed
atom Pinned {
    override fn hashInto(self, borrow state: mut HashState<*>) {
        state.addRaw(7)
    }
}

// atoms in a union make an enum
typealias Color = Red | Green | Blue

// exhaustive over the atoms, so no else is needed
fn describe(c: Color) -> String = when c {
    is Red -> "warm"
    is Green -> "calm"
    is Blue -> "cold"
}

fn pick(n: S32) -> Color = when {
    n == 0 -> Red
    n == 1 -> Green
    else -> Blue
}

fn nameOf(n: Named) -> String = n.name()

fn unitOrNull(returnNull: Bool) -> Unit? {
    if returnNull {
        return null
    }
    return Unit
}

fn show(stdout: mut PrintStream, what: String, result: Bool) {
    stdout.println(what + ": " + (if (result) "yes" else "no"))
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    var n = 0
    while n < 3 {
        stdout.println(describe(pick(n)))
        set n += 1
    }

    // dynamic dispatch on the static instance
    stdout.println(nameOf(Red))
    stdout.println(Green.name())

    unit: Any = Unit
    red: Any = Red
    show(stdout, "Unit is Unit", unit is Unit)
    show(stdout, "Red is Green", red is Green)
    show(stdout, "Red is Named", red is Named)
    show(stdout, "pick(0) is Red", pick(0) is Red)

    // atoms compare by identity
    show(stdout, "Red == Red", Red == Red)
    show(stdout, "Red == Green", Red == Green)
    show(stdout, "Red != Blue", Red != Blue)
    show(stdout, "pick(1) == Green", pick(1) == Green)
    show(stdout, "pick(2) == pick(2)", pick(2) == pick(2))
    show(stdout, "pick(0) == pick(1)", pick(0) == pick(1))
    show(stdout, "Red == 5", Red == 5)
    show(stdout, "Red == red", Red == red)
    show(stdout, "Unit == Unit", Unit == Unit)
    show(stdout, "Red == null", Red == null)
    show(stdout, "Unit? with Unit is null", isNull(unitOrNull(false)))
    show(stdout, "Unit? with null is null", isNull(unitOrNull(true)))

    // the hash depends on the simple name only, and is the same on every compilation
    stdout.println("hash of Red: " + Red.hashWith(PolynomialRollingHash.default()).toString())
    stdout.println("hash of Green: " + Green.hashWith(PolynomialRollingHash.default()).toString())
    stdout.println("hash of Pinned: " + Pinned.hashWith(PolynomialRollingHash.default()).toString())
}
