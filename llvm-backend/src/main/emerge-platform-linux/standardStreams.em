package emerge.platform

import emerge.std.io.{ByteSink, ByteSource, Utf8PrintStream}
import emerge.linux.libc.{write, readFromFd, getErrno, EINTR}
import emerge.ffi.c.addressOfFirst
import emerge.std.io.{IOException, PrintStream}

FD_STDIN: S32 = 0
FD_STDOUT: S32 = 1
FD_STDERR: S32 = 2

// The standard input of the process. There is one, so there is one instance of this class.
export unique class StandardIn : ByteSource {
    export nothrow constructor {
        mixin FileDescriptorSource(FD_STDIN)
    }
}

// The standard output of the process. There is one, so there is one instance of this class.
export unique class StandardOut : PrintStream {
    export nothrow constructor {
        mixin FileDescriptorPrintStream(FD_STDOUT)
    }
}

// The standard error output of the process. There is one, so there is one instance of this class.
export unique class StandardError : PrintStream {
    export nothrow constructor {
        mixin FileDescriptorPrintStream(FD_STDERR)
    }
}

// The LLVM backend constructs one for standard error when a thread starts, for the runtime to print panics to; it
// relies on the name and the constructor of this class.
token class FileDescriptorPrintStream : PrintStream {
    private fd: S32 = init

    nothrow constructor {
        mixin Utf8PrintStream::<mut FileDescriptorSink>(FileDescriptorSink(self.fd))
    }
}

// writes to a file descriptor it does not own: it doesn't close it
token class FileDescriptorSink : ByteSink {
    private fd: S32 = init

    override fn write(self: mut _, data: read Array<S8>) {
        writeFully(self.fd, data)
    }

    override fn flush(self: mut _) {}
}

// reads from a file descriptor it does not own: it doesn't close it
token class FileDescriptorSource : ByteSource {
    private fd: S32 = init

    override fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord = readOnce(self.fd, target)
}

// writes all of [data] to [fd], retrying where write(2) wrote only a part
// @throws WriteFailedException
fn writeFully(fd: S32, data: read Array<S8>) {
    var bufToWrite: read Array<S8> = data
    while bufToWrite.size > 0 {
        writeResult = write(fd, bufToWrite.addressOfFirst(), bufToWrite.size)
        if writeResult < 0 {
            errno = getErrno()
            if errno == EINTR {
                continue
            }
            throw WriteFailedException(errno)
        }

        set bufToWrite = bufToWrite.sliceOrPanic(writeResult.asUWord(), bufToWrite.size)
    }
}

// one read(2) into [target], repeated only if it was interrupted
// @return the number of bytes read; 0 at the end
// @throws ReadFailedException
fn readOnce(fd: S32, borrow target: mut Array<S8>) -> UWord {
    if target.size == 0 {
        return 0
    }
    while true {
        result = readFromFd(fd, target.addressOfFirst(), target.size)
        if result >= 0 {
            return result.asUWord()
        }
        errno = getErrno()
        if errno != EINTR {
            throw ReadFailedException(errno)
        }
    }
    return 0
}

private class WriteFailedException : IOException {
    errno: S32 = init

    constructor {
        mixin ThrowableTrait("write(2) failed, errno = " + self.errno.toString())
    }
}

private class ReadFailedException : IOException {
    errno: S32 = init

    constructor {
        mixin ThrowableTrait("read(2) failed, errno = " + self.errno.toString())
    }
}
