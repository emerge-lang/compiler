package emerge.linux.libc

import emerge.ffi.c.*

export EAGAIN: S32 = 11
export EBADF: S32 = 9
export EDESTADDRREQ: S32 = 89
export EDQUOT: S32 = 122
export EFAULT: S32 = 14
export EFBIG: S32 = 27
export EINTR: S32 = 4
export EINVAL: S32 = 22
export EIO: S32 = 5
export ENOSPC: S32 = 28
export EPERM: S32 = 1
export EPIPE: S32 = 32

export external(C, "__errno_location") nothrow fn errnoLocation() -> CPointer<S32>

export nothrow fn getErrno() -> S32 = errnoLocation().pointed

export ENOENT: S32 = 2
export ENXIO: S32 = 6
export EACCES: S32 = 13
export EEXIST: S32 = 17
export EXDEV: S32 = 18
export ENOTDIR: S32 = 20
export EISDIR: S32 = 21
export EROFS: S32 = 30
export ENAMETOOLONG: S32 = 36
export ENOTEMPTY: S32 = 39
export ELOOP: S32 = 40
export EOPNOTSUPP: S32 = 95
