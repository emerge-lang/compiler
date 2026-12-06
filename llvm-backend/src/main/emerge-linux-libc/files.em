package emerge.linux.libc

import emerge.ffi.c.COpaquePointer

// values for x86_64

export O_RDONLY: S32 = 0
export O_WRONLY: S32 = 1
export O_CREAT: S32 = 64
export O_EXCL: S32 = 128
export O_NOCTTY: S32 = 256
export O_TRUNC: S32 = 512
export O_APPEND: S32 = 1024
export O_NONBLOCK: S32 = 2048
export O_DIRECTORY: S32 = 65536
export O_NOFOLLOW: S32 = 131072
export O_CLOEXEC: S32 = 524288
export O_PATH: S32 = 2097152

export AT_FDCWD: S32 = -100
export AT_SYMLINK_NOFOLLOW: S32 = 256
export AT_REMOVEDIR: S32 = 512

export F_GETFL: S32 = 3
export F_SETFL: S32 = 4

export RENAME_NOREPLACE: U32 = 1

// the bits of st_mode that tell the type of a file
export S_IFMT: U64 = 61440
export S_IFDIR: U64 = 16384
export S_IFREG: U64 = 32768
export S_IFLNK: U64 = 40960

// the size of struct stat, in 64-bit words. Fields, as indices into an Array<U64> of that size:
// st_dev 0, st_ino 1, st_nlink 2, st_mode in the lower 32 bits of 3, st_size 6
export STAT_SIZE_IN_WORDS: UWord = 18

// the mode argument is only read with O_CREAT; openat is variadic in C, the x86_64 calling convention makes this
// declaration work
export external(C) nothrow fn openat(dirfd: S32, path: COpaquePointer, flags: S32, mode: U32) -> S32

export external(C, "close") nothrow fn closeFd(fd: S32) -> S32

export external(C) nothrow fn fstat(fd: S32, statbuf: COpaquePointer) -> S32

export external(C) nothrow fn fstatat(dirfd: S32, path: COpaquePointer, statbuf: COpaquePointer, flags: S32) -> S32

export external(C) nothrow fn mkdirat(dirfd: S32, path: COpaquePointer, mode: U32) -> S32

export external(C) nothrow fn unlinkat(dirfd: S32, path: COpaquePointer, flags: S32) -> S32

export external(C) nothrow fn renameat2(olddirfd: S32, oldpath: COpaquePointer, newdirfd: S32, newpath: COpaquePointer, flags: U32) -> S32

export external(C) nothrow fn symlinkat(target: COpaquePointer, newdirfd: S32, linkpath: COpaquePointer) -> S32

export external(C) nothrow fn readlinkat(dirfd: S32, path: COpaquePointer, buf: COpaquePointer, bufsiz: UWord) -> SWord

export external(C) nothrow fn ftruncate(fd: S32, length: S64) -> S32

export external(C) nothrow fn fsync(fd: S32) -> S32

// variadic in C, see openat
export external(C) nothrow fn fcntl(fd: S32, cmd: S32, arg: S32) -> S32

export external(C) nothrow fn getdents64(fd: S32, dirp: COpaquePointer, count: UWord) -> SWord
