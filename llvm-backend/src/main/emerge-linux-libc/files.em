package emerge.linux.libc

import emerge.ffi.c.COpaquePointer

export O_RDONLY: S32 = 0
export O_WRONLY: S32 = 1
export O_CREAT: S32 = 64
export O_EXCL: S32 = 128
export O_NOCTTY: S32 = 256
export O_TRUNC: S32 = 512
export O_APPEND: S32 = 1024
export O_NONBLOCK: S32 = 2048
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

// the size of struct stat, in 64-bit words; depends on the target architecture
export intrinsic nothrow fn statSizeInWords() -> UWord

// st_dev and st_ino sit in the first two words of struct stat on every architecture, and st_size in the seventh
export STAT_WORD_DEVICE: UWord = 0
export STAT_WORD_INODE: UWord = 1
export STAT_WORD_SIZE: UWord = 6

// the remaining fields are not in the same place on every architecture, so they are read by the backend
// O_DIRECTORY and O_NOFOLLOW are the two open flags whose value differs between the architectures
export intrinsic nothrow fn openFlagDirectory() -> S32

export intrinsic nothrow fn openFlagNoFollow() -> S32

// @param statBuf points to a buffer of [statSizeInWords] words that fstat or one of its relatives has filled
export intrinsic nothrow fn statMode(statBuf: COpaquePointer) -> U64

// @param statBuf points to a buffer of [statSizeInWords] words that fstat or one of its relatives has filled
export intrinsic nothrow fn statLinkCount(statBuf: COpaquePointer) -> U64

// the mode argument is only read with O_CREAT; openat is variadic in C, and the calling conventions of the
// supported architectures pass a variadic argument the same way a declared one would, so this declaration works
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

private intrinsic nothrow fn syscallNumberGetdents64() -> UWord

// variadic in C, see openat
private external(C, "syscall") nothrow fn getdents64Syscall(number: UWord, fd: S32, dirp: COpaquePointer, count: UWord) -> SWord

// makes the syscall itself because androids libc has no function for it
export nothrow fn getdents64(fd: S32, dirp: COpaquePointer, count: UWord) -> SWord = getdents64Syscall(syscallNumberGetdents64(), fd, dirp, count)
