package emerge.linux.libc

import emerge.ffi.c.COpaquePointer

export external(C) nothrow fn write(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C, "read") nothrow fn readFromFd(fd: S32, buf: COpaquePointer, count: UWord) -> SWord

export external(C) nothrow fn pread(fd: S32, buf: COpaquePointer, count: UWord, offset: SWord) -> SWord

export external(C) nothrow fn malloc(nBytes: UWord) -> COpaquePointer

export external(C) nothrow fn free(allocation: COpaquePointer) -> Unit

export external(C) nothrow fn strlen(string: COpaquePointer) -> UWord

export external(C) nothrow fn memcpy(destination: COpaquePointer, source: COpaquePointer, nBytes: UWord) -> COpaquePointer

export external(C) nothrow fn getenv(name: COpaquePointer) -> COpaquePointer?

export external(C) nothrow fn setenv(name: COpaquePointer, value: COpaquePointer, overwrite: S32) -> S32

export external(C) nothrow fn unsetenv(name: COpaquePointer) -> S32

// the current char** environ global; unlike the envp passed at startup, libc can replace it
export intrinsic nothrow fn currentEnvironment() -> COpaquePointer?

export external(C) nothrow fn exit(status: S32) -> Nothing

// for getauxval: the address of the program headers of the executable in memory
export AT_PHDR: UWord = 3

export external(C) nothrow fn getauxval(type: UWord) -> UWord

export external(C) nothrow fn dladdr(address: COpaquePointer, info: COpaquePointer) -> S32
