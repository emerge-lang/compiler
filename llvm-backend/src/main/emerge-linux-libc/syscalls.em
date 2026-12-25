package emerge.linux.libc

import emerge.ffi.c.COpaquePointer

export external(C) nothrow fn write(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C, "read") nothrow fn readFromFd(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C) nothrow fn pread(fd: S32, buf: COpaquePointer, count: UWord, offset: SWord) -> SWord

export external(C) nothrow fn malloc(nBytes: UWord) -> COpaquePointer

export external(C) nothrow fn free(allocation: COpaquePointer) -> Unit

export external(C) nothrow fn exit(status: S32) -> Nothing

// for getauxval: the address of the program headers of the executable in memory
export AT_PHDR: UWord = 3

export external(C) nothrow fn getauxval(type: UWord) -> UWord

export external(C) nothrow fn dladdr(address: COpaquePointer, info: COpaquePointer) -> S32
