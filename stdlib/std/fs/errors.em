package emerge.std.fs

import emerge.std.io.IOException

// resolving a name to a file or directly yielded no results
export atom NotFound

// a file or directly with the given name already exists
export atom AlreadyExists

export atom PermissionDenied

// a directory was required, something else has the name
export atom NotADirectory

// something other than a directory was required, a directory has the name
export atom IsADirectory

// a regular file was required, something else has the name (a FIFO, a socket, a device)
export atom NotARegularFile

// a symbolic link has the name; Directory never follows one
export atom IsASymbolicLink

export atom DirectoryNotEmpty

// the directory a handle refers to was deleted; nothing can be created in it
export atom DirectoryRemoved

// the operation would have to move something across file systems, or between implementations of Directory
export atom CrossDevice

// the name or path is not allowed, or not valid for this Directory implementation
export atom InvalidName

// the implementation of Directory cannot do the operation in one step, or not at all
export atom Unsupported

export atom Other

export typealias FileSystemErrorKind = NotFound | AlreadyExists | PermissionDenied
    | NotADirectory | IsADirectory | NotARegularFile | IsASymbolicLink
    | DirectoryNotEmpty | DirectoryRemoved | CrossDevice | InvalidName | Unsupported | Other

// What went wrong with an object of a file system. Failures of the way to the objects (a broken connection, a
// timeout) are other IOExceptions.
export class FileSystemException : IOException {
    export kind: FileSystemErrorKind = init
    // the path the operation was given, for the message
    export path: String = init
    // for the message: "errno 2", "S3 NoSuchKey", ...
    export detail: String = init

    export constructor {
        mixin ThrowableTrait(describe(self.kind) + ": " + self.path + " (" + self.detail + ")")
    }
}

export fn describe(kind: FileSystemErrorKind) -> String = when kind {
    is NotFound -> "not found"
    is AlreadyExists -> "already exists"
    is PermissionDenied -> "permission denied"
    is NotADirectory -> "not a directory"
    is IsADirectory -> "is a directory"
    is NotARegularFile -> "not a regular file"
    is IsASymbolicLink -> "is a symbolic link"
    is DirectoryNotEmpty -> "directory not empty"
    is DirectoryRemoved -> "the directory was removed"
    is CrossDevice -> "cannot move across file systems"
    is InvalidName -> "invalid name"
    is Unsupported -> "not supported"
    is Other -> "file system error"
}

// whether [e] is a FileSystemException of [kind]
export fn isFileSystemError(e: Throwable, kind: FileSystemErrorKind) -> Bool = e is FileSystemException and e.kind == kind
