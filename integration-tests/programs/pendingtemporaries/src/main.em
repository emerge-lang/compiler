package pendingtemporaries

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.std.io.PrintStream
import emerge.std.collections.ArrayList
import emerge.core.range.UWordRange

// An expression can be left while the expressions around it already have evaluated some of their parts: when something
// throws, and with return, break and continue. These parts have to be released then.

class Oops : Throwable {
    nothrow constructor {
        mixin ThrowableTrait("oops")
    }
}

class Thing {
    var n: S32 = init

    fn combine(self, other: Thing) -> S32 = self.n * 10 + other.n
    operator fn plus(self: read _, operand: Thing) -> own Thing = Thing(self.n + operand.n)
}

class InPlace {
    var n: S32 = init
    operator fn addToSelf(self: mut _, operand: Thing) {
        set self.n += operand.n
    }
}

class Holder {
    var thing: Thing = init
    var inPlace: mut InPlace = InPlace(0)
    set fn virtual(self: mut _, value: Thing) {
        set self.thing = value
    }
    get fn virtual(self) -> Thing = self.thing
}

fn fresh(n: S32) -> own Thing = Thing(n)
fn freshHolder() -> own Holder = Holder(Thing(1))
fn freshHolderOrNull() -> own Holder? = Holder(Thing(1))
fn freshOrNull(n: S32) -> own Thing? = if (n == 0) null else Thing(n)

fn failing(fail: Bool) -> own Thing {
    if fail {
        throw Oops()
    }
    return Thing(7)
}

fn failingIndex(fail: Bool) -> UWord {
    if fail {
        throw Oops()
    }
    return 1
}

fn sum(a: Thing, b: Thing, c: Thing) -> S32 = a.n * 100 + b.n * 10 + c.n

fn argument(fail: Bool) -> S32 = sum(fresh(1), fresh(2), failing(fail))
fn nestedArgument(fail: Bool) -> S32 = sum(fresh(1), Thing(sum(fresh(2), fresh(3), failing(fail))), fresh(4))
fn receiver(fail: Bool) -> S32 = fresh(1).combine(failing(fail))
fn nullSafeReceiver(fail: Bool) -> S32 = freshOrNull(3)?.combine(failing(fail)) ?: 0
fn arrayElement(fail: Bool) -> S32 {
    things: Array<Thing> = [fresh(1), fresh(2), failing(fail)]
    return things[2].n
}
fn throwAsArgument(fail: Bool) -> S32 {
    return sum(fresh(1), fresh(2), if (fail) throw Oops() else fresh(3))
}
fn assignMember(fail: Bool) -> S32 {
    set freshHolder().thing = failing(fail)
    return 1
}
fn assignMemberNullSafe(fail: Bool) -> S32 {
    set freshHolderOrNull()?.thing = failing(fail)
    return 1
}
fn assignVirtualMember(fail: Bool) -> S32 {
    set freshHolder().virtual = failing(fail)
    return 1
}
fn plusAssignVariable(fail: Bool) -> S32 {
    var a = fresh(1)
    set a += failing(fail)
    return a.n
}
fn plusAssignMember(fail: Bool) -> S32 {
    set freshHolder().thing += failing(fail)
    return 1
}
fn plusAssignVirtualMember(fail: Bool) -> S32 {
    set freshHolder().virtual += failing(fail)
    return 1
}
fn plusAssignMemberNullSafe(fail: Bool) -> S32 {
    set freshHolderOrNull()?.thing += failing(fail)
    return 1
}
fn plusAssignInPlace(fail: Bool) -> S32 {
    set freshHolder().inPlace += failing(fail)
    return 1
}
fn listOfThings() -> mut ArrayList<Thing> {
    list: mut _ = ArrayList::<Thing>()
    list.append(fresh(1))
    list.append(fresh(2))
    return list
}
fn plusAssignElement(fail: Bool) -> S32 {
    set listOfThings()[1] += failing(fail)
    return 1
}
fn plusAssignElementFailingIndex(fail: Bool) -> S32 {
    set listOfThings()[failingIndex(fail)] += fresh(3)
    return 1
}

class Sliced {
    var thing: read Thing = Thing(1)
    operator fn slice(self, start: UWord, end: UWord) -> read Thing = self.thing
    operator fn setAtIndex(self: mut _, borrow range: read UWordRange, capture value: read Thing) {
        set self.thing = value
    }
}
fn freshSliced() -> own Sliced = Sliced()
// the end of the range is evaluated only once, so the statement holds it; the start is a literal
fn plusAssignSlice(fail: Bool) -> S32 {
    set freshSliced()[0..<failingIndex(false)] += failing(fail)
    return 1
}
fn plusAssignSliceFailingIndex(fail: Bool) -> S32 {
    set freshSliced()[0..<failingIndex(fail)] += fresh(3)
    return 1
}

// the try is inside the argument: the other arguments are still needed after the catch
fn tryInArgument(fail: Bool) -> S32 {
    return sum(fresh(1), fresh(2), try {
        a = fresh(3)
        Thing(sum(a, fresh(4), failing(fail)))
    } catch e {
        fresh(9)
    })
}

fn returnInArgument(leave: Bool) -> S32 {
    return sum(fresh(1), fresh(2), if (leave) return 5 else fresh(3))
}
fn returnInPlusAssign(leave: Bool) -> S32 {
    set listOfThings()[1] += freshOrNull(if (leave) 0 else 1) ?: return 5
    return 1
}
fn breakAndContinueInArgument() -> S32 {
    var result = 0
    var i = 0
    while i < 10 {
        set i += 1
        set result += sum(fresh(0), fresh(1), if (i == 2) continue else if (i == 5) break else fresh(i))
    }
    return result
}
fn loopInArgument(fail: Bool) -> S32 {
    return sum(fresh(1), fresh(2), if fail {
        // leaves only the loop, not the invocation
        while true {
            fresh(3).combine(break)
        }
        fresh(4)
    } else {
        fresh(5)
    })
}

fn report(stdout: mut PrintStream, name: String, result: S32) {
    stdout.println(name + ": " + result.toString())
}

fn runAll(stdout: mut PrintStream, fail: Bool) {
    try {
        report(stdout, "argument", argument(fail))
    } catch e {
        stdout.println("argument threw")
    }
    try {
        report(stdout, "nestedArgument", nestedArgument(fail))
    } catch e {
        stdout.println("nestedArgument threw")
    }
    try {
        report(stdout, "receiver", receiver(fail))
    } catch e {
        stdout.println("receiver threw")
    }
    try {
        report(stdout, "nullSafeReceiver", nullSafeReceiver(fail))
    } catch e {
        stdout.println("nullSafeReceiver threw")
    }
    try {
        report(stdout, "arrayElement", arrayElement(fail))
    } catch e {
        stdout.println("arrayElement threw")
    }
    try {
        report(stdout, "throwAsArgument", throwAsArgument(fail))
    } catch e {
        stdout.println("throwAsArgument threw")
    }
    try {
        report(stdout, "assignMember", assignMember(fail))
    } catch e {
        stdout.println("assignMember threw")
    }
    try {
        report(stdout, "assignMemberNullSafe", assignMemberNullSafe(fail))
    } catch e {
        stdout.println("assignMemberNullSafe threw")
    }
    try {
        report(stdout, "assignVirtualMember", assignVirtualMember(fail))
    } catch e {
        stdout.println("assignVirtualMember threw")
    }
    try {
        report(stdout, "plusAssignVariable", plusAssignVariable(fail))
    } catch e {
        stdout.println("plusAssignVariable threw")
    }
    try {
        report(stdout, "plusAssignMember", plusAssignMember(fail))
    } catch e {
        stdout.println("plusAssignMember threw")
    }
    try {
        report(stdout, "plusAssignVirtualMember", plusAssignVirtualMember(fail))
    } catch e {
        stdout.println("plusAssignVirtualMember threw")
    }
    try {
        report(stdout, "plusAssignMemberNullSafe", plusAssignMemberNullSafe(fail))
    } catch e {
        stdout.println("plusAssignMemberNullSafe threw")
    }
    try {
        report(stdout, "plusAssignInPlace", plusAssignInPlace(fail))
    } catch e {
        stdout.println("plusAssignInPlace threw")
    }
    try {
        report(stdout, "plusAssignElement", plusAssignElement(fail))
    } catch e {
        stdout.println("plusAssignElement threw")
    }
    try {
        report(stdout, "plusAssignElementFailingIndex", plusAssignElementFailingIndex(fail))
    } catch e {
        stdout.println("plusAssignElementFailingIndex threw")
    }
    try {
        report(stdout, "plusAssignSlice", plusAssignSlice(fail))
    } catch e {
        stdout.println("plusAssignSlice threw")
    }
    try {
        report(stdout, "plusAssignSliceFailingIndex", plusAssignSliceFailingIndex(fail))
    } catch e {
        stdout.println("plusAssignSliceFailingIndex threw")
    }
    try {
        report(stdout, "tryInArgument", tryInArgument(fail))
    } catch e {
        stdout.println("BUG: tryInArgument threw")
    }

    // here, what is evaluated already belongs to the function with the try block itself
    try {
        report(stdout, "argument in try", sum(fresh(1), fresh(2), failing(fail)))
    } catch e {
        stdout.println("argument in try threw")
    }

    report(stdout, "returnInArgument", returnInArgument(fail))
    report(stdout, "returnInPlusAssign", returnInPlusAssign(fail))
    report(stdout, "loopInArgument", loopInArgument(fail))
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    stdout.println("nothing fails")
    runAll(stdout, false)
    stdout.println("everything fails")
    runAll(stdout, true)
    report(stdout, "breakAndContinueInArgument", breakAndContinueInArgument())
}
