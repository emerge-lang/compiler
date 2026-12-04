package emerge.linux.libc

import emerge.ffi.c.COpaquePointer

export external(C) nothrow fn write(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C, "read") nothrow fn readFromFd(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C) nothrow fn malloc(nBytes: UWord) -> COpaquePointer

export external(C) nothrow fn free(allocation: COpaquePointer) -> Unit

export external(C) nothrow fn exit(status: S32) -> Nothing
