package argv

import emerge.ffi.c.{COpaquePointer, CString}

external(C, "puts") nothrow fn cPuts(value: COpaquePointer) -> S32

fn printLine(value: String) {
    cValue = CString.of(value)
    cPuts(cValue.pointer)
}

fn main(args: const Array<OsString>) {
    if args.size != 4 {
        printLine("wrong argument count")
        return
    }
    if args[0].bytes.size == 0 {
        printLine("empty argv[0]")
        return
    }

    printLine("argv only")
    foreach index in 1..<args.size {
        printLine(args[index].toString())
    }
}
