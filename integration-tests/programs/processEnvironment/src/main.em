package processEnvironment

import emerge.core.utf8.InvalidUtf8Exception
import emerge.ffi.c.{COpaquePointer, CString}
import emerge.platform.World
import emerge.std.io.StandardOut
import emerge.std.process.{EnvironmentException, ProcessEnvironment}

external(C, "getenv") nothrow fn cGetenv(name: COpaquePointer) -> COpaquePointer?
external(C, "setenv") nothrow fn cSetenv(name: COpaquePointer, value: COpaquePointer, overwrite: S32) -> S32
external(C, "strcmp") nothrow fn cStrcmp(first: COpaquePointer, second: COpaquePointer) -> S32

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    env = ProcessEnvironment.take(world)!!

    name = OsString.of("EMERGE_INTEGRATION_ENV")
    stdout.println("initial: " + env[name]!!.toString())
    previous = env.setAtIndex(name, OsString.of("from emerge"))
    stdout.println("set previous: " + previous!!.toString())
    stdout.println("live lookup: " + env[name]!!.toString())

    cName = CString.of("EMERGE_INTEGRATION_ENV")
    cExpected = CString.of("from emerge")
    stdout.println("C sees Emerge: " + (cStrcmp(cGetenv(cName.pointer)!!, cExpected.pointer) == 0).toString())

    otherName = OsString.of("EMERGE_INTEGRATION_ENV_C")
    cOtherName = CString.of("EMERGE_INTEGRATION_ENV_C")
    cOtherValue = CString.of("from C")
    stdout.println("C set succeeded: " + (cSetenv(cOtherName.pointer, cOtherValue.pointer, 1) == 0).toString())
    stdout.println("Emerge sees C: " + env[otherName]!!.toString())
    cUpdatedValue = CString.of("from C again")
    stdout.println("C update succeeded: " + (cSetenv(cOtherName.pointer, cUpdatedValue.pointer, 1) == 0).toString())
    stdout.println("Emerge sees C update: " + env[otherName]!!.toString())

    invalidName = OsString.of("EMERGE_INTEGRATION_ENV_INVALID")
    env.remove(invalidName)
    previousInvalid = env.setAtIndex(invalidName, OsString.ofBytes([-1 as S8]))
    stdout.println("invalid was absent: " + isNull(previousInvalid).toString())
    stdout.println("raw byte: " + env[invalidName]!!.bytes[0].toU8Lossy().toString())
    try {
        env[invalidName]!!.toString()
        stdout.println("UTF-8: missing error")
    } catch e {
        if e is InvalidUtf8Exception {
            stdout.println("UTF-8: caught")
        } else {
            throw e
        }
    }
    stdout.println("raw after catch: " + env[invalidName]!!.bytes[0].toU8Lossy().toString())

    removeName = OsString.of("EMERGE_INTEGRATION_ENV_REMOVE")
    stdout.println("remove initially present: " + env.contains(removeName).toString())
    removed = env.remove(removeName)
    stdout.println("remove previous: " + removed!!.toString())
    stdout.println("remove lookup: " + env.contains(removeName).toString())
    stdout.println("second remove absent: " + isNull(env.remove(removeName)).toString())

    addedName = OsString.of("EMERGE_INTEGRATION_ENV_ADDED")
    env.remove(addedName)
    snapshotName = OsString.of("EMERGE_INTEGRATION_ENV_SNAPSHOT")
    snapshot: mut _ = env.asRange()
    snapshotSize = snapshot.size
    set env[snapshotName] = OsString.of("after")
    set env[addedName] = OsString.of("new")
    stdout.println("live after snapshot: " + env[snapshotName]!!.toString())
    stdout.println("live size grew: " + (env.size == snapshotSize + 1).toString())
    stdout.println("snapshot size stable: " + (snapshot.size == snapshotSize).toString())

    var snapshotValue = "missing"
    var snapshotMatches: S32 = 0
    var snapshotSeesC = false
    var snapshotHasAddition = false
    while snapshot.size > 0 {
        entry = snapshot.front
        if entry.key.equals(snapshotName) {
            set snapshotValue = entry.value.toString()
            set snapshotMatches = snapshotMatches + 1
        }
        if entry.key.equals(otherName) {
            set snapshotSeesC = entry.value.toString() == "from C again"
        }
        if entry.key.equals(addedName) {
            set snapshotHasAddition = true
        }
        snapshot.popFront()
    }
    stdout.println("snapshot value: " + snapshotValue)
    stdout.println("snapshot matches: " + snapshotMatches.toString())
    stdout.println("snapshot sees C: " + snapshotSeesC.toString())
    stdout.println("snapshot has addition: " + snapshotHasAddition.toString())

    try {
        env.setAtIndex(OsString.of("BAD=NAME"), OsString.of("value"))
        stdout.println("error operation: missing error")
    } catch e {
        if e is EnvironmentException {
            stdout.println("error operation: " + e.operation)
            stdout.println("error errno nonzero: " + (e.errno != 0).toString())
        } else {
            throw e
        }
    }
}
