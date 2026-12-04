package emerge.platform

import emerge.linux.libc.write
import emerge.ffi.c.addressOfFirst
import emerge.std.io.{ByteSource, PrintStream}

FD_STDIN: S32 = 0
FD_STDOUT: S32 = 1
FD_STDERR: S32 = 2

// for the runtime, which has to report what went wrong while it prints a stack trace during a panic.
// It writes to the file descriptor directly, and not through a PrintStream: that code must not throw and must
// not allocate, as it also runs when no memory is left.
nothrow fn printError(str: String) {
    write(FD_STDERR, str.utf8Data.addressOfFirst(), str.utf8Data.size)
}

export unique class StandardIn : ByteSource {
    export nothrow constructor {
        mixin FileDescriptorSource(FD_STDIN)
    }
}

export unique class StandardOut : PrintStream {
    export nothrow constructor {
        mixin FileDescriptorPrintStream(FD_STDOUT)
    }
}

export unique class StandardError : PrintStream {
    export nothrow constructor {
        mixin FileDescriptorPrintStream(FD_STDERR)
    }
}