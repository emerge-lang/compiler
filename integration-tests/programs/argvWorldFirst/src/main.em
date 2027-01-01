package argvWorldFirst

import emerge.ffi.c.{COpaquePointer, CString}
import emerge.platform.World

external(C, "puts") nothrow fn cPuts(value: COpaquePointer) -> S32

fn printLine(value: String) {
    cValue = CString.of(value)
    cPuts(cValue.pointer)
}

fn main(world: read World, args: const Array<OsString>) {
    if args.size != 4 {
        printLine("wrong argument count")
        return
    }

    printLine("world first")
    foreach index in 1..<args.size {
        printLine(args[index].toString())
    }
}
