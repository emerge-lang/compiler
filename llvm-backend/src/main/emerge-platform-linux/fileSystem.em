package emerge.platform

import emerge.std.fs.*
import emerge.std.collections.ArrayList
import emerge.core.hash.HashState
import emerge.ffi.c.addressOfFirst
import emerge.linux.libc.*

// The file system of the local OS: the authority over all files the process can reach. There is one, so there is
// one instance of this class. Whoever takes it hands down the directories the rest of the program needs.
export unique class FileSystem {
    export nothrow constructor {}

    // [path] is a native path; a relative one is resolved against the working directory. Symbolic links in it are
    // followed: whoever wrote it means what the OS makes of it.
    // @throws FileSystemException NotADirectory if [path] names something other than a directory
    export fn directory(self: read _, path: String) -> read Directory = LinuxDirectory(openNativeDirectory(path))

    // like [directory], as `mut`
    export fn directoryMut(self: mut _, path: String) -> own Directory = LinuxDirectory(openNativeDirectory(path))

    export fn workingDirectory(self: read _) -> read Directory = LinuxDirectory(openNativeDirectory("."))

    export fn workingDirectoryMut(self: mut _) -> own Directory = LinuxDirectory(openNativeDirectory("."))

    // the native paths of the roots of the file system. Names, not facts, like Directory.entries
    export fn roots(self: read _) -> own Array<String> = Array.new::<String>(1, "/")
}

// A directory file descriptor. Every operation on it is a *at system call on that descriptor; paths are resolved
// one component at a time, and with O_NOFOLLOW, so no symbolic link is followed.
token class LinuxDirectory : Directory {
    private fd: S32 = init

    destructor {
        closeFd(self.fd)
    }

    override fn identity(self: read _) -> FileIdentity = statusOf(self.fd, ".").identity()

    override fn entries(self: read _) -> own Array<PathComponent> {
        // a description of its own, so that the position in the directory starts at the beginning, and doesn't
        // change that of other listings
        listing = Descriptor(openNamed(self.fd, DOT_C, O_RDONLY | O_DIRECTORY | O_CLOEXEC, "."))
        names: mut _ = ArrayList::<PathComponent>()
        buffer: mut _ = Array.new::<S8>(32768, 0 as S8)
        while true {
            nRead = getdents64(listing.fd, buffer.addressOfFirst(), buffer.size)
            if nRead < 0 {
                errno = getErrno()
                if errno == EINTR {
                    continue
                }
                if errno == ENOENT {
                    throw FileSystemException(DirectoryRemoved, ".", "errno " + errno.toString())
                }
                throw fileSystemError(errno, ".")
            }
            if nRead == 0 {
                break
            }

            // struct linux_dirent64: d_ino (8 bytes), d_off (8), d_reclen (2), d_type (1), d_name (NUL-terminated)
            var offset: UWord = 0
            while offset < nRead.asUWord() {
                recordLength = buffer[offset + 16].asU8().toUWord() + buffer[offset + 17].asU8().toUWord() * 256
                nameStart = offset + 19
                var nameEnd = nameStart
                while buffer[nameEnd] != 0 {
                    set nameEnd = nameEnd + 1
                }
                if not isDotOrDotDot(buffer, nameStart, nameEnd) {
                    name: own _ = Array.new::<S8>(nameEnd - nameStart, 0 as S8)
                    Array.copy(buffer, nameStart, name, 0, nameEnd - nameStart)
                    names.append(PathComponent.ofBytes(name))
                }
                set offset = offset + recordLength
            }
        }
        return names.copyToArray()
    }

    override fn open(self: read _, path: RelativePath) -> Entry = openEntry(self.fd, path)

    override fn openMut(self: mut _, path: RelativePath) -> EntryMut = openEntry(self.fd, path)

    override fn subdirectory(self: read _, path: RelativePath) -> read Directory = LinuxDirectory(openDirectoryAt(self.fd, path))

    override fn subdirectoryMut(self: mut _, path: RelativePath) -> own Directory = LinuxDirectory(openDirectoryAt(self.fd, path))

    override fn openForReading(self: read _, path: RelativePath) -> own FileReader {
        parent = walkToParent(self.fd, path)
        file = Descriptor(openLast(parent, O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY | O_CLOEXEC, NO_MODE, path))
        requireRegularFile(statusOf(file.fd, path.toString()), path)
        clearNonBlocking(file.fd)
        return LinuxFileReader(file.release())
    }

    override fn openForWriting(self: mut _, path: RelativePath, mode: WriteMode) -> own FileWriter {
        flags = when mode {
            is CreateNew -> O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_NOCTTY | O_CLOEXEC
            is Truncate -> O_WRONLY | O_CREAT | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY | O_CLOEXEC
            is Append -> O_WRONLY | O_CREAT | O_APPEND | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY | O_CLOEXEC
        }
        parent = walkToParent(self.fd, path)
        file = Descriptor(openLast(parent, flags, NEW_FILE_MODE, path))
        // nothing is truncated before it is known to be a regular file
        requireRegularFile(statusOf(file.fd, path.toString()), path)
        if mode is Truncate {
            if ftruncate(file.fd, 0) != 0 {
                throw fileSystemError(getErrno(), path.toString())
            }
        }
        clearNonBlocking(file.fd)
        return LinuxFileWriter(file.release())
    }

    override fn createDirectory(self: mut _, path: RelativePath) -> own Directory {
        parent = walkToParent(self.fd, path)
        if mkdirat(parent.fd, parent.name.addressOfFirst(), NEW_DIRECTORY_MODE) != 0 {
            throw errorAt(getErrno(), parent, path)
        }
        return LinuxDirectory(openLast(parent, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, NO_MODE, path))
    }

    override fn createSymbolicLink(self: mut _, path: RelativePath, target: String) {
        parent = walkToParent(self.fd, path)
        cTarget = nativePathToC(target)
        if symlinkat(cTarget.addressOfFirst(), parent.fd, parent.name.addressOfFirst()) != 0 {
            throw errorAt(getErrno(), parent, path)
        }
    }

    override fn deleteFile(self: mut _, path: RelativePath) {
        parent = walkToParent(self.fd, path)
        if unlinkat(parent.fd, parent.name.addressOfFirst(), 0) != 0 {
            throw errorAt(getErrno(), parent, path)
        }
    }

    override fn deleteDirectory(self: mut _, path: RelativePath) {
        parent = walkToParent(self.fd, path)
        if unlinkat(parent.fd, parent.name.addressOfFirst(), AT_REMOVEDIR) != 0 {
            throw errorAt(getErrno(), parent, path)
        }
    }

    override fn rename(self: mut _, from: RelativePath, to: RelativePath, mode: RenameMode) {
        renameBetween(self.fd, from, self.fd, to, mode)
    }

    override fn moveTo(self: mut _, from: RelativePath, borrow target: mut Directory, to: RelativePath, mode: RenameMode) {
        if not (target is LinuxDirectory) {
            throw FileSystemException(CrossDevice, from.toString(), "the target is no directory of the local file system")
        }
        renameBetween(self.fd, from, target.fd, to, mode)
    }

    override fn sync(self: mut _) {
        if fsync(self.fd) != 0 {
            throw fileSystemError(getErrno(), ".")
        }
    }
}

token class LinuxFileReader : FileReader {
    private var fd: S32 = init

    destructor {
        if self.fd >= 0 {
            closeFd(self.fd)
        }
    }

    override fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord {
        requireOpen(self.fd)
        return readOnce(self.fd, target)
    }

    override fn identity(self: read _) -> FileIdentity {
        requireOpen(self.fd)
        return statusOf(self.fd, "").identity()
    }

    override fn currentSize(self: read _) -> U64 {
        requireOpen(self.fd)
        return statusOf(self.fd, "").size
    }

    override fn close(self: mut _) {
        if self.fd < 0 {
            return
        }
        fd = self.fd
        set self.fd = -1
        if closeFd(fd) != 0 {
            throw fileSystemError(getErrno(), "")
        }
    }
}

token class LinuxFileWriter : FileWriter {
    private var fd: S32 = init

    destructor {
        if self.fd >= 0 {
            closeFd(self.fd)
        }
    }

    override fn write(self: mut _, data: read Array<S8>) {
        requireOpen(self.fd)
        writeFully(self.fd, data)
    }

    override fn flush(self: mut _) {}

    override fn identity(self: read _) -> FileIdentity {
        requireOpen(self.fd)
        return statusOf(self.fd, "").identity()
    }

    override fn currentSize(self: read _) -> U64 {
        requireOpen(self.fd)
        return statusOf(self.fd, "").size
    }

    override fn sync(self: mut _) {
        requireOpen(self.fd)
        if fsync(self.fd) != 0 {
            throw fileSystemError(getErrno(), "")
        }
    }

    override fn close(self: mut _) {
        if self.fd < 0 {
            return
        }
        fd = self.fd
        set self.fd = -1
        if closeFd(fd) != 0 {
            throw fileSystemError(getErrno(), "")
        }
    }
}

// an O_PATH descriptor of the link itself
token class LinuxSymbolicLink : SymbolicLink {
    private fd: S32 = init

    destructor {
        closeFd(self.fd)
    }

    override fn identity(self: read _) -> FileIdentity = statusOf(self.fd, "").identity()

    override fn target(self: read _) -> String {
        var buffer: mut Array<S8> = Array.new::<S8>(256, 0 as S8)
        while true {
            // with an empty path, readlinkat reads the link the descriptor refers to
            length = readlinkat(self.fd, EMPTY_C.addressOfFirst(), buffer.addressOfFirst(), buffer.size)
            if length < 0 {
                throw fileSystemError(getErrno(), "")
            }
            if length.asUWord() < buffer.size {
                target: own _ = Array.new::<S8>(length.asUWord(), 0 as S8)
                Array.copy(buffer, 0, target, 0, length.asUWord())
                return String.fromUtf8(target)
            }
            // the target may have been cut off
            set buffer = Array.new::<S8>(buffer.size * 2, 0 as S8)
        }
        return ""
    }
}

// an O_PATH descriptor: a device is never opened for real, which can have effects of its own
token class LinuxSpecialFile : SpecialFile {
    private fd: S32 = init

    destructor {
        closeFd(self.fd)
    }

    override fn identity(self: read _) -> FileIdentity = statusOf(self.fd, "").identity()
}

class LinuxFileIdentity : FileIdentity {
    device: U64 = init
    inode: U64 = init

    override operator fn equals(self, borrow other: read FileIdentity) -> Bool {
        return other is LinuxFileIdentity and other.device == self.device and other.inode == self.inode
    }

    override fn hashInto(self, borrow state: mut HashState<*>) {
        state.addRaw(self.device.asUWord())
        state.addRaw(self.inode.asUWord())
    }
}

// what fstat tells about an open file
class FileStatus {
    device: U64 = init
    inode: U64 = init
    links: U64 = init
    // st_mode
    mode: U64 = init
    size: U64 = init

    fn type(self) -> U64 = self.mode & S_IFMT

    fn identity(self) -> own LinuxFileIdentity = LinuxFileIdentity(self.device, self.inode)
}

// a descriptor that is closed when the last reference goes away, unless it was released
token class Descriptor {
    var fd: S32 = init

    destructor {
        if self.fd >= 0 {
            closeFd(self.fd)
        }
    }

    // from now on, the caller closes the descriptor
    fn release(self: mut _) -> S32 {
        fd = self.fd
        set self.fd = -1
        return fd
    }
}

// the directory that holds the last component of a path, and that component as a C string
token class ParentDirectory {
    fd: S32 = init
    // whether this has to close [fd]
    owned: Bool = init
    // NUL-terminated
    name: Array<S8> = init

    destructor {
        if self.owned {
            closeFd(self.fd)
        }
    }
}

private NO_MODE: U32 = 0
private NEW_FILE_MODE: U32 = 438       // 0666, before the umask
private NEW_DIRECTORY_MODE: U32 = 511  // 0777, before the umask
private DOT_C: Array<S8> = [46, 0]
private EMPTY_C: Array<S8> = [0]

// opens the directories along [path] below [directoryFd], one component at a time, without following symbolic links
private fn walkToParent(directoryFd: S32, path: RelativePath) -> mut ParentDirectory {
    var parent: mut ParentDirectory = ParentDirectory(directoryFd, false, cString(path.components[0].bytes))
    foreach index in 1..<path.components.size {
        next = openLast(parent, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, NO_MODE, path)
        set parent = ParentDirectory(next, true, cString(path.components[index].bytes))
    }
    return parent
}

private fn openDirectoryAt(directoryFd: S32, path: RelativePath) -> S32 {
    parent = walkToParent(directoryFd, path)
    return openLast(parent, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, NO_MODE, path)
}

// opens what [path] names without following it, and tells by the open descriptor what it is
private fn openEntry(directoryFd: S32, path: RelativePath) -> EntryMut {
    parent = walkToParent(directoryFd, path)
    handle: mut _ = Descriptor(openLast(parent, O_PATH | O_NOFOLLOW | O_CLOEXEC, NO_MODE, path))
    status = statusOf(handle.fd, path.toString())
    type = status.type()
    if type == S_IFDIR {
        return LinuxDirectory(reopen(handle, status, O_RDONLY | O_DIRECTORY | O_CLOEXEC, parent, path))
    }
    if type == S_IFREG {
        return LinuxFileReader(reopen(handle, status, O_RDONLY | O_CLOEXEC, parent, path))
    }
    if type == S_IFLNK {
        return LinuxSymbolicLink(handle.release())
    }
    return LinuxSpecialFile(handle.release())
}

// opens the object that the O_PATH descriptor [handle] refers to again, with [flags], through /proc/self/fd, which
// does not look up the name again. Without /proc, it opens the name and checks that it found the same object.
private fn reopen(borrow handle: read Descriptor, borrow status: read FileStatus, flags: S32, borrow parent: read ParentDirectory, path: RelativePath) -> S32 {
    procPath = nativePathToC("/proc/self/fd/" + handle.fd.toString())
    fd = openat(AT_FDCWD, procPath.addressOfFirst(), flags, 0)
    if fd >= 0 {
        return fd
    }
    errno = getErrno()
    if errno != ENOENT {
        throw fileSystemError(errno, path.toString())
    }

    byName = Descriptor(openLast(parent, flags | O_NOFOLLOW | O_NONBLOCK | O_NOCTTY, NO_MODE, path))
    found = statusOf(byName.fd, path.toString())
    if found.device != status.device or found.inode != status.inode {
        throw FileSystemException(NotFound, path.toString(), "replaced while it was opened")
    }
    clearNonBlocking(byName.fd)
    return byName.release()
}

// opens the last component of the path that [parent] was opened for
private fn openLast(borrow parent: read ParentDirectory, flags: S32, mode: U32, path: RelativePath) -> S32 {
    fd = openat(parent.fd, parent.name.addressOfFirst(), flags, mode)
    if fd < 0 {
        throw errorAt(getErrno(), parent, path)
    }
    return fd
}

private fn openNamed(directoryFd: S32, borrow cName: read Array<S8>, flags: S32, pathForMessages: String) -> S32 {
    fd = openat(directoryFd, cName.addressOfFirst(), flags, 0)
    if fd < 0 {
        throw fileSystemError(getErrno(), pathForMessages)
    }
    return fd
}

private fn openNativeDirectory(path: String) -> S32 {
    cPath = nativePathToC(path)
    return openNamed(AT_FDCWD, cPath, O_RDONLY | O_DIRECTORY | O_CLOEXEC, path)
}

private fn renameBetween(fromDirectoryFd: S32, from: RelativePath, toDirectoryFd: S32, to: RelativePath, mode: RenameMode) {
    fromParent = walkToParent(fromDirectoryFd, from)
    toParent = walkToParent(toDirectoryFd, to)
    flags: U32 = if mode is FailIfExists RENAME_NOREPLACE else 0
    if renameat2(fromParent.fd, fromParent.name.addressOfFirst(), toParent.fd, toParent.name.addressOfFirst(), flags) != 0 {
        errno = getErrno()
        if errno == ENOENT {
            throw errorAt(errno, fromParent, from)
        }
        throw fileSystemError(errno, from.toString())
    }
}

private fn statusOf(fd: S32, pathForMessages: String) -> own FileStatus {
    buffer: mut _ = Array.new::<U64>(STAT_SIZE_IN_WORDS, 0 as U64)
    if fstat(fd, buffer.addressOfFirst()) != 0 {
        throw fileSystemError(getErrno(), pathForMessages)
    }
    return FileStatus(buffer[0], buffer[1], buffer[2], buffer[3] & (4294967295 as U64), buffer[6])
}

private fn requireRegularFile(borrow status: read FileStatus, path: RelativePath) {
    type = status.type()
    if type == S_IFDIR {
        throw FileSystemException(IsADirectory, path.toString(), "a regular file is required")
    }
    if type == S_IFLNK {
        throw FileSystemException(IsASymbolicLink, path.toString(), "a regular file is required")
    }
    if type != S_IFREG {
        throw FileSystemException(NotARegularFile, path.toString(), "a regular file is required")
    }
}

private fn requireOpen(fd: S32) {
    if fd < 0 {
        throw FileSystemException(Other, "", "the file is closed")
    }
}

private fn clearNonBlocking(fd: S32) {
    flags = fcntl(fd, F_GETFL, 0)
    if flags < 0 or fcntl(fd, F_SETFL, flags & (not O_NONBLOCK)) < 0 {
        throw fileSystemError(getErrno(), "")
    }
}

// the error for a failed operation on the last component of the path [parent] was opened for. Tells apart the
// cases errno doesn't: O_DIRECTORY | O_NOFOLLOW fails with ENOTDIR on a symbolic link, and creating something in
// a deleted directory with ENOENT.
private fn errorAt(errno: S32, borrow parent: read ParentDirectory, path: RelativePath) -> own FileSystemException {
    if errno == ENOTDIR and isSymbolicLinkAt(parent) {
        return FileSystemException(IsASymbolicLink, path.toString(), "symbolic links are not followed")
    }
    if errno == ENOENT and isRemoved(parent.fd) {
        return FileSystemException(DirectoryRemoved, path.toString(), "errno " + errno.toString())
    }
    return fileSystemError(errno, path.toString())
}

// whether the last component of [parent] is a symbolic link. Only to choose an error: by the time this answers,
// it can be wrong.
private nothrow fn isSymbolicLinkAt(borrow parent: read ParentDirectory) -> Bool {
    buffer: mut _ = Array.new::<U64>(STAT_SIZE_IN_WORDS, 0 as U64)
    if fstatat(parent.fd, parent.name.addressOfFirst(), buffer.addressOfFirst(), AT_SYMLINK_NOFOLLOW) != 0 {
        return false
    }
    return buffer.getOrPanic(3) & S_IFMT == S_IFLNK
}

// whether the directory [fd] refers to was deleted. Its link count is 0 then, but not on every file system
// (virtiofs reports 2); listing it fails with ENOENT on all of them.
private nothrow fn isRemoved(fd: S32) -> Bool {
    status: mut _ = Array.new::<U64>(STAT_SIZE_IN_WORDS, 0 as U64)
    if fstat(fd, status.addressOfFirst()) == 0 and status.getOrPanic(2) == 0 {
        return true
    }

    listing = openat(fd, DOT_C.addressOfFirst(), O_RDONLY | O_DIRECTORY | O_CLOEXEC, NO_MODE)
    if listing < 0 {
        return false
    }
    entries: mut _ = Array.new::<S8>(1024, 0 as S8)
    nRead = getdents64(listing, entries.addressOfFirst(), entries.size)
    errno = getErrno()
    closeFd(listing)
    return nRead < 0 and errno == ENOENT
}

private fn fileSystemError(errno: S32, path: String) -> own FileSystemException {
    kind: FileSystemErrorKind = when {
        errno == ENOENT -> NotFound
        errno == EEXIST -> AlreadyExists
        errno == EACCES or errno == EPERM or errno == EROFS -> PermissionDenied
        errno == ENOTDIR -> NotADirectory
        errno == EISDIR -> IsADirectory
        errno == ELOOP -> IsASymbolicLink
        errno == ENOTEMPTY -> DirectoryNotEmpty
        errno == EXDEV -> CrossDevice
        errno == ENAMETOOLONG -> InvalidName
        errno == ENXIO -> NotARegularFile
        errno == EOPNOTSUPP -> Unsupported
        else -> Other
    }
    return FileSystemException(kind, path, "errno " + errno.toString())
}

// [bytes] and a NUL
private fn cString(borrow bytes: read Array<S8>) -> own Array<S8> {
    result: own _ = Array.new::<S8>(bytes.size + 1, 0 as S8)
    Array.copy(bytes, 0, result, 0, bytes.size)
    return result
}

// @throws FileSystemException InvalidName if [path] contains NUL
private fn nativePathToC(path: String) -> own Array<S8> {
    foreach byte in path.utf8Data {
        if byte == 0 {
            throw FileSystemException(InvalidName, path, "a path cannot contain NUL")
        }
    }
    return cString(path.utf8Data)
}

private fn isDotOrDotDot(borrow buffer: read Array<S8>, start: UWord, end: UWord) -> Bool {
    if end == start + 1 {
        return buffer[start] == 46
    }
    if end == start + 2 {
        return buffer[start] == 46 and buffer[start + 1] == 46
    }
    return false
}
