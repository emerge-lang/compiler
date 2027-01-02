package arrays

import emerge.std.io.PrintStream
class Thing {
    x: S32 = init
}

class ArrayBaseLifetime {
    weakBase: Weak<Array<S32>> = init
    strongSlice: Array<S32> = init
}

class ThingArrayLifetime {
    weakBase: Weak<Array<Thing>> = init
    weakOutside: Weak<Thing> = init
    weakInside: Weak<Thing> = init
    strongSlice: Array<Thing> = init
}

fn ordinarySliceBaseLifetime(makeEmpty: Bool) -> mut ArrayBaseLifetime {
    base: Array<S32> = [1, 2, 3, 4]
    weakBase = Weak::<Array<S32>>(base)
    strongSlice = if (makeEmpty) base.slice(2, 2) else base.slice(1, 3)
    return ArrayBaseLifetime(weakBase, strongSlice)
}

fn trimmedBaseLifetime(makeEmpty: Bool) -> mut ArrayBaseLifetime {
    base: Array<S32> = [1, 2, 3, 4]
    weakBase = Weak::<Array<S32>>(base)
    strongSlice = if (makeEmpty) base.slice(2, 2).trimmed() else base.slice(1, 3).trimmed()
    return ArrayBaseLifetime(weakBase, strongSlice)
}

fn trimmedThingLifetime() -> mut ThingArrayLifetime {
    outside = Thing(1)
    inside = Thing(2)
    weakOutside = Weak::<Thing>(outside)
    weakInside = Weak::<Thing>(inside)
    base: Array<Thing> = [outside, inside, Thing(3)]
    weakBase = Weak::<Array<Thing>>(base)
    strongSlice = base.slice(1, 2).trimmed()
    return ThingArrayLifetime(weakBase, weakOutside, weakInside, strongSlice)
}

fn makeWeakArray(stdout: mut PrintStream) -> Weak<Array<S32>> {
    a: Array<S32> = [1, 2, 3, 4]
    w = Weak::<Array<S32>>(a.slice(1, 3))
    strong = w.toStrongOrNull()
    stdout.println(sumS32(strong!!).toString())
    return w
}

fn makeWeakThing(stdout: mut PrintStream) -> Weak<Thing> {
    t = Thing(7)
    w = Weak::<Thing>(t)
    strong = w.toStrongOrNull()
    stdout.println(strong!!.x.toString())
    return w
}

fn makeWeakThingNoAccess() -> Weak<Thing> {
    t = Thing(8)
    return Weak::<Thing>(t)
}

fn weakTests(stdout: mut PrintStream) {
    wn = makeWeakThingNoAccess()
    if isNull(wn.toStrongOrNull()) {
        stdout.println("weak thing without access is gone")
    }

    wa = makeWeakArray(stdout)
    if isNull(wa.toStrongOrNull()) {
        stdout.println("weak array is gone")
    }

    wt = makeWeakThing(stdout)
    if isNull(wt.toStrongOrNull()) {
        stdout.println("weak thing is gone")
    }

    kept: Array<S32> = [5, 6, 7]
    wk = Weak::<Array<S32>>(kept)
    stdout.println(sumS32(wk.toStrongOrNull()!!).toString())
    stdout.println(sumS32(kept).toString())

    ordinaryBase = ordinarySliceBaseLifetime(false)
    if isNull(ordinaryBase.weakBase.toStrongOrNull()) {
        stdout.println("BUG: ordinary slice lost its base")
    } else {
        stdout.println("ordinary slice keeps its base")
    }
    stdout.println(sumS32(ordinaryBase.strongSlice).toString())

    trimmedBase = trimmedBaseLifetime(false)
    if isNull(trimmedBase.weakBase.toStrongOrNull()) {
        stdout.println("trimmed slice releases its base")
    } else {
        stdout.println("BUG: trimmed slice keeps its base")
    }
    stdout.println(sumS32(trimmedBase.strongSlice).toString())

    ordinaryEmpty = ordinarySliceBaseLifetime(true)
    if isNull(ordinaryEmpty.weakBase.toStrongOrNull()) {
        stdout.println("BUG: empty ordinary slice lost its base")
    } else {
        stdout.println("empty ordinary slice keeps its base")
    }
    stdout.println(ordinaryEmpty.strongSlice.size.toString())

    trimmedEmpty = trimmedBaseLifetime(true)
    if isNull(trimmedEmpty.weakBase.toStrongOrNull()) {
        stdout.println("empty trimmed slice releases its base")
    } else {
        stdout.println("BUG: empty trimmed slice keeps its base")
    }
    stdout.println(trimmedEmpty.strongSlice.size.toString())

    thingLifetime = trimmedThingLifetime()
    if isNull(thingLifetime.weakBase.toStrongOrNull()) {
        stdout.println("trimmed thing array releases its base")
    } else {
        stdout.println("BUG: trimmed thing array keeps its base")
    }
    if isNull(thingLifetime.weakOutside.toStrongOrNull()) {
        stdout.println("element outside trimmed range is gone")
    } else {
        stdout.println("BUG: element outside trimmed range is alive")
    }
    copiedThing = thingLifetime.weakInside.toStrongOrNull()
    if isNull(copiedThing) {
        stdout.println("BUG: copied element is gone")
    } else {
        stdout.println(copiedThing!!.x.toString())
    }
    stdout.println(thingLifetime.strongSlice[0].x.toString())

    stdout.println("weak done")
}
