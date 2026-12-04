package emerge.std.fs

import emerge.std.io.{ByteSource, ByteSink}
import emerge.core.hash.Hashable

// fails with AlreadyExists if anything has the name
export atom CreateNew
// empties an existing regular file, or creates one
export atom Truncate
// writes at the end of an existing regular file, or creates one
export atom Append
export typealias WriteMode = CreateNew | Truncate | Append

export atom ReplaceExisting
// fails with AlreadyExists if anything has the target name
export atom FailIfExists
export typealias RenameMode = ReplaceExisting | FailIfExists

// What an object of a file system is, as opposed to what it is named. It stays the same while a handle to the object
// is open. Each implementation of Directory has its own kind, equal only to its own kind: (device, inode) on Linux.
// Identities are only comparable while handles to both objects are held: once an object is deleted, its identity
// can be reused.
export interface FileIdentity : const NonToken & Equatable<FileIdentity> & Hashable {}

// what a name referred to at the instant it was opened, without following a symbolic link
export typealias Entry = own FileReader | read Directory | own SymbolicLink | own SpecialFile
export typealias EntryMut = own FileReader | own Directory | own SymbolicLink | own SpecialFile

// An open handle to a directory: the token for what is below it. It is the directory it was opened on, not the
// name it was opened by: if the directory is renamed, the handle follows it.
//
// The rules every implementation follows:
// * every path is resolved below this directory, and a symbolic link is never followed: a path through one fails
//   with IsASymbolicLink.
// * nothing answers a question about a name: facts come from handles.
// * an operation is done in one step, or not at all: what an implementation cannot do in one step throws
//   Unsupported, and is never emulated.
// Every operation throws a FileSystemException for what went wrong with the objects, and may throw other
// IOExceptions for what went wrong on the way to them.
export token interface Directory {
    export fn identity(self: read _) -> FileIdentity

    // @return the names in this directory, without "." and "..". Names, not facts: by the time one is used, it can
    // name something else, or nothing.
    export fn entries(self: read _) -> own Array<PathComponent>

    // opens what [path] names, whatever it is; a symbolic link is opened as such, not followed
    export fn open(self: read _, path: RelativePath) -> Entry

    // @throws FileSystemException NotADirectory if [path] names something else
    export fn subdirectory(self: read _, path: RelativePath) -> read Directory

    // @throws FileSystemException NotARegularFile or IsADirectory if [path] names something else
    export fn openForReading(self: read _, path: RelativePath) -> own FileReader

    // like [open], with a directory as `mut`
    export fn openMut(self: mut _, path: RelativePath) -> EntryMut

    // like [subdirectory], as `mut`
    export fn subdirectoryMut(self: mut _, path: RelativePath) -> own Directory

    // @throws FileSystemException NotARegularFile or IsADirectory if [path] names something other than a regular
    // file, AlreadyExists for [CreateNew] if anything has the name
    export fn openForWriting(self: mut _, path: RelativePath, mode: WriteMode) -> own FileWriter

    // creates an empty directory
    // @return a handle to it
    export fn createDirectory(self: mut _, path: RelativePath) -> own Directory

    // creates a symbolic link at [path] that points to [target]. The target is stored as it is, and not resolved.
    export fn createSymbolicLink(self: mut _, path: RelativePath, target: LinkTarget)

    // removes the name [path] of a file, a symbolic link or a special file
    // @throws FileSystemException IsADirectory if [path] names a directory
    export fn deleteFile(self: mut _, path: RelativePath)

    // removes the empty directory [path]
    // @throws FileSystemException NotADirectory, DirectoryNotEmpty
    export fn deleteDirectory(self: mut _, path: RelativePath)

    // gives what [from] names the name [to], in one step
    export fn rename(self: mut _, from: RelativePath, to: RelativePath, mode: RenameMode)

    // gives what [from] names the name [to] in [target], in one step
    // @throws FileSystemException CrossDevice if [target] is on another file system, or of another implementation
    export fn moveTo(self: mut _, from: RelativePath, borrow target: mut Directory, to: RelativePath, mode: RenameMode)

    // makes the changes to this directory durable. That is: creating, deleting and renaming names in it
    export fn sync(self: mut _)
}

// An open regular file, to read from. Reading moves the position in the file, so it takes the reader as `mut`.
// The destructor closes the file if [close] wasn't called.
export token interface FileReader : ByteSource {
    export fn identity(self: read _) -> FileIdentity

    // asks for the size on every call; others can change it
    export fn currentSize(self: read _) -> U64

    // later calls of other functions throw
    export fn close(self: mut _)
}

// An open regular file, to write to. Writes are not buffered. The destructor closes the file if [close] wasn't
// called, and ignores errors: close it to learn whether all went well.
export token interface FileWriter : ByteSink {
    export fn identity(self: read _) -> FileIdentity

    // asks for the size on every call; others can change it
    export fn currentSize(self: read _) -> U64

    // makes what was written durable
    export fn sync(self: mut _)

    // later calls of other functions throw
    export fn close(self: mut _)
}

export token interface SymbolicLink {
    export fn identity(self: read _) -> FileIdentity

    // the path the link points to, read through the handle and not by name again
    export fn target(self: read _) -> LinkTarget
}

// a FIFO, a socket or a device: it can be told apart, and nothing else
export token interface SpecialFile {
    export fn identity(self: read _) -> FileIdentity
}
