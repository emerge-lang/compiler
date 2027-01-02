package initializationflow

import emerge.std.io.StandardOut
import emerge.platform.World

class Thing {}

class Slot {
    var weak: Weak<Thing>? = null
}

fn weakStatus(slot: read Slot) -> String = if (isNull(slot.weak!!.toStrongOrNull())) "released" else "alive"

fn writeThenReturn(leave: Bool, slot: mut Slot) {
    var value: mut Thing?
    if leave {
        set value = Thing()
        set slot.weak = Weak::<Thing>(value!!)
        set value = null
        return
    }
    set value = Thing()
    set slot.weak = Weak::<Thing>(value!!)
    set value = null
}

fn initializedOnContinuingPath(leave: Bool, slot: mut Slot) -> Bool {
    var value: mut Thing?
    if leave {
        return false
    } else {
        set value = Thing()
    }
    set slot.weak = Weak::<Thing>(value!!)
    set value = Thing()
    previousReleased = isNull(slot.weak!!.toStrongOrNull())
    set value = null
    return previousReleased
}

class Oops : Throwable {
    nothrow constructor {
        mixin ThrowableTrait("expected")
    }
}

class Constructed {
    cond: Bool = init
    x: S32

    constructor {
        if self.cond {
            throw Oops()
        } else {
            set self.x = 42
        }
    }
}

fn writeBeforeCaughtThrow(slot: mut Slot) -> Bool {
    var value: mut Thing?
    try {
        set value = Thing()
        set slot.weak = Weak::<Thing>(value!!)
        throw Oops()
    } catch e {
    }
    set value = Thing()
    previousReleased = isNull(slot.weak!!.toStrongOrNull())
    set slot.weak = Weak::<Thing>(value!!)
    set value = null
    return previousReleased
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    writeSlot: mut _ = Slot()
    writeThenReturn(false, writeSlot)
    stdout.println("write false: " + weakStatus(writeSlot))
    writeThenReturn(true, writeSlot)
    stdout.println("write true: " + weakStatus(writeSlot))

    previousSlot: mut _ = Slot()
    previousReleased = initializedOnContinuingPath(false, previousSlot)
    stdout.println("previous drop: " + previousReleased.toString())
    stdout.println("previous cleanup: " + weakStatus(previousSlot))

    caughtWriteSlot: mut _ = Slot()
    caughtWriteReleased = writeBeforeCaughtThrow(caughtWriteSlot)
    stdout.println("caught write drop: " + caughtWriteReleased.toString())

    constructed = Constructed(false)
    stdout.println("constructor: " + constructed.x.toString())
}
