# File I/O

This file describes file system access through emerges standard library: the API, why it is shaped by [tokens](tokens.md) the way it is, and how
the platform module implements it on Linux. This is the first version; what it leaves out is listed in
[known gaps](#known-gaps) and [left for later](#left-for-later).

This document describes the shared implementation for the Linux targets. The API itself is meant to work on Windows
and macOS as well; what those target implementations need is collected in
[file-io-windows-macos.md](file-io-windows-macos.md), and is out of scope for now.

I/O is blocking.

## The idea

The token is a **directory**, not the file system. A `Directory` is an open handle to one directory, and every path
handed to it is relative to it and cannot leave it. A function that is passed a `read Directory` can read below that
directory, and nothing else; one that is passed a `mut Directory` can also change things below it. Paths are plain
values, `const` and no tokens, and grant nothing.

```
fn writeReport(borrow out: mut Directory, report: String) {   // can write below `out`, and nowhere else
    out.writeText(RelativePath.parse("report.txt"), report)
}
```

Authority over the whole file system comes from the root, through the `unique` class `emerge.std.fs.FileSystem`.
`main` takes it and hands down the directories the rest of the program needs.

`Directory` is a `token interface`. The file system of the local OS is one implementation of it; an S3 bucket, an
archive or an in-memory directory for tests are others, constructed from whatever gives them their authority and not
from `FileSystem` (see [other implementations](#other-implementations-of-directory)). Code that takes a
`read Directory` works on all of them.

Three rules follow from the handle being the token. They are the contract of `Directory`, and bind every
implementation:

* **Names are resolved once, at the boundary.** `FileSystem` turns a native path into a handle; a `Directory` method
  turns a `RelativePath` into a handle or performs one action on it. After that, everything works on handles. A
  `Directory` is the directory it was opened on, not the name it was opened by: if the directory is renamed, the
  handle follows it; if another one takes its name, the handle does not see it.
* **Nothing answers a question about a name.** There is no `exists(path)`, no `metadata(path)`, no function of a
  path whose answer is only accurate at the moment it is given. Facts come from open handles; the kind of an object
  is the type of its handle. Every operation that takes a path does its check and its action in one step: one
  system call, one request.
* **An operation is atomic, or it is not offered.** An implementation that cannot do an operation in one step
  throws `Unsupported`, and never emulates it with several: a `rename` that copies and deletes would break exactly
  what the API promises. Non-atomic helpers exist, under names that say so.

The second and third rule are what keep check-then-act races (TOCTOU) out of code written against this API: there is nothing
to check that could be out of date when the action follows.

## Paths

```
package emerge.std.fs

// one name inside a directory, as the target OS stores it: the raw bytes on Linux
export class PathComponent : const NonToken & Equatable<PathComponent> & Hashable {
    export bytes: const Array<S8> = init

    export fn of(name: String) -> own PathComponent    // rejects "", ".", "..", "/" and NUL
    export fn ofBytes(bytes: const Array<S8>) -> own PathComponent  // for implementations of Directory
    export fn toString(self) -> String?                 // null if the name is not valid UTF-8
    export fn toDisplayString(self) -> String           // replaces invalid sequences with U+FFFD, for messages
}

// one or more components; it always stays below the directory it is resolved against
export class RelativePath : const NonToken & Equatable<RelativePath> & Hashable {
    export components: const Array<PathComponent> = init

    export fn parse(str: String) -> own RelativePath    // splits on "/"; rejects absolute paths and ".."
    export fn of(name: PathComponent) -> own RelativePath
    export operator fn divideBy(self, other: String) -> own RelativePath        // base / "day1.txt"
    export operator fn divideBy(self, other: RelativePath) -> own RelativePath
    export get fn parent(self) -> RelativePath?         // null for a single component
    export get fn fileName(self) -> PathComponent       // the last component
    export fn toString(self) -> String                  // for messages
}

// what a symbolic link points to, as the target OS stores it: any path, absolute or relative, ".." included
export class LinkTarget : const NonToken & Equatable<LinkTarget> & Hashable {
    export bytes: const Array<S8> = init

    export fn of(target: String) -> own LinkTarget     // rejects "" and NUL
    export fn ofBytes(bytes: const Array<S8>) -> own LinkTarget
    export fn toString(self) -> String?                 // null if the target is not valid UTF-8
    export fn toDisplayString(self) -> String
}
```

`parse` leaves out empty components and `.`: `"a//./b/"` is `a/b`. A path without any component is rejected with
`InvalidName`, as is one that starts with `/` or contains `..` or NUL.

`PathComponent` exists because a `String` is valid UTF-8 and a file name on Linux need not be. Listing a directory
must not fail on a name that is no `String`, and the name has to be usable to open the file.

`LinkTarget` exists for the same reason: reading a link must not fail on a target that is no `String`, and copying
a link has to create the same target. It is no `RelativePath`, as a target can be absolute or lead upwards
(`../shared/config`). Nothing in the API resolves a target, so it cannot lead out of a directory either.

`..` is rejected instead of being resolved lexically: `a/..` is not the directory `a` is in if `a` is a symbolic link,
and resolving it on the file system could leave the directory.

There is no type for absolute paths. They come from users (command line arguments, configuration files) as strings,
and only `FileSystem` takes them. As a `String`, such a path has to be valid UTF-8, which a path on Linux need not be;
see `OsString` in [left for later](#left-for-later).

## The root token

```
package emerge.std.fs

export unique class FileSystem {
    // [path] is a native path; a relative one is resolved against the working directory.
    // Symbolic links in it are followed: the user wrote it and means what the OS makes of it.
    export fn directory(self: read _, path: String) -> read Directory
    export fn directoryMut(self: mut _, path: String) -> own Directory
    export fn workingDirectory(self: read _) -> read Directory
    export fn workingDirectoryMut(self: mut _) -> own Directory

    // the native paths of the roots of the file system, e.g. ["/"]. Names, not facts, like Directory.entries
    export fn roots(self: read _) -> own Array<String>
}
```

It is a `unique` class and not a factory on `World`: it grants authority over everything, so whoever takes it decides
who gets which part of it.

It is declared in the standard library, so that `import emerge.std.fs.*` is all a program needs; each method forwards
to a function in the platform module's `emerge.platform.fs` package, such as
`openDirectoryMut(borrow fs: mut FileSystem, path)`.
Those functions take the token as a parameter: any code can call into `emerge.platform`, and without the token they
would grant authority over all files to whoever calls them.

## Directories

```
package emerge.std.fs

// opened from a Directory without following a symbolic link: what the name referred to at that instant
typealias Entry = own FileReader | read Directory | own SymbolicLink | own SpecialFile
typealias EntryMut = own FileReader | own Directory | own SymbolicLink | own SpecialFile

export token interface Directory {
    export fn identity(self: read _) -> FileIdentity

    // observing
    export fn entries(self: read _) -> own Array<PathComponent>     // without "." and ".."
    export fn open(self: read _, path: RelativePath) -> Entry
    export fn subdirectory(self: read _, path: RelativePath) -> read Directory   // NotADirectory otherwise
    export fn openForReading(self: read _, path: RelativePath) -> own FileReader // NotARegularFile otherwise

    // changing
    export fn openMut(self: mut _, path: RelativePath) -> EntryMut
    export fn subdirectoryMut(self: mut _, path: RelativePath) -> own Directory
    export fn openForWriting(self: mut _, path: RelativePath, mode: WriteMode) -> own FileWriter
    export fn createDirectory(self: mut _, path: RelativePath) -> own Directory
    export fn createSymbolicLink(self: mut _, path: RelativePath, target: LinkTarget)
    export fn deleteFile(self: mut _, path: RelativePath)       // also removes symbolic links and special files
    export fn deleteDirectory(self: mut _, path: RelativePath)  // only an empty one
    export fn rename(self: mut _, from: RelativePath, to: RelativePath, mode: RenameMode)
    export fn moveTo(self: mut _, from: RelativePath, borrow target: mut Directory, to: RelativePath, mode: RenameMode)
    export fn sync(self: mut _)                                  // makes the changes to the directory durable
}

atom CreateNew          // fails with AlreadyExists if anything has the name
atom Truncate           // empties an existing regular file, or creates one
atom Append
typealias WriteMode = CreateNew | Truncate | Append

atom ReplaceExisting
atom FailIfExists
typealias RenameMode = ReplaceExisting | FailIfExists
```

**Symbolic links are never followed** by a `Directory` method. Every component of a path is resolved on its own; each
but the last has to be a directory and none may be a symbolic link, or the operation fails with `IsASymbolicLink`.
Together with `..` being rejected, no relative path leaves its directory. A symbolic link is something to open, to
read the target of, and to act on deliberately. Mount points are crossed, as they cannot be created without
privileges.

**The `read`/`mut` pairs** (`open` and `openMut`, `subdirectory` and `subdirectoryMut`) exist because a handle opened
through a directory must not grant more than that directory. A cast cannot make a `read` token `mut`, so returning
`read Directory` holds. Should functions ever be generic over the mutability of `self` (`self: M _ -> M Directory`),
each pair becomes one function.

**`entries()` lists names, not facts.** It is the one place the API hands out names, and it cannot be avoided: it is
how a program learns what is there. A name is something to try, not a claim about an object: all a program can do
with it is an atomic operation (open, delete, rename), which fails cleanly if the name has changed in the meantime.
The kind of an entry is not listed for this reason (`d_type` would be a claim); `open` tells it.

`entries()` reads all names at once, into an array. A listing that reads as it goes would hold an open descriptor
and change as it is read, so `foreach` could not go over it: `foreach` calls `Iterable.asRange`, which takes the
iterable as `read`.

```
// counts the regular files below [dir]; every fact comes from a handle
fn countFiles(borrow dir: read Directory) -> UWord {
    var n: UWord = 0
    foreach name in dir.entries() {
        try {
            entry = dir.open(RelativePath.of(name))
            if entry is FileReader {
                set n = n + 1
            } else if entry is Directory {
                set n = n + countFiles(entry)
            }
        } catch e {
            // the name went away after it was listed
            if not isFileSystemError(e, NotFound) {
                throw e
            }
        }
    }
    return n
}
```

A `when` over an `Entry` needs an `else` branch: the compiler cannot tell that the four branches are exhaustive,
as the interfaces are exported and other modules can implement them.

**`moveTo`** fails with `CrossDevice` when the two directories are on different file systems, and when the target
is of another implementation of `Directory` (a local directory and an S3 bucket). Copying and deleting is a
convenience function on top, `moveByCopying`, never what `moveTo` does on its own.

## Files and other handles

```
package emerge.std.fs

// what an object is, as opposed to what it is named; stays the same while the handle is open. Each implementation
// of Directory has its own, equal only to its own kind: (device, inode) on Linux, (bucket, key, version id) on S3.
// Only comparable while both handles are held: once an object is deleted, its identity can be reused
export interface FileIdentity : const NonToken & Equatable<FileIdentity> & Hashable {}

export token interface FileReader : ByteSource {
    export fn identity(self: read _) -> FileIdentity
    export fn currentSize(self: read _) -> U64      // asks the OS on every call; others can change it
    export fn close(self: mut _)
}

export token interface FileWriter : ByteSink {
    export fn identity(self: read _) -> FileIdentity
    export fn currentSize(self: read _) -> U64
    export fn sync(self: mut _)                      // fsync
    export fn close(self: mut _)
}

export token interface SymbolicLink {
    export fn identity(self: read _) -> FileIdentity
    export fn target(self: read _) -> LinkTarget     // read through the handle, not the name
}

// a FIFO, a socket or a device: it can be told apart, and nothing else
export token interface SpecialFile {
    export fn identity(self: read _) -> FileIdentity
}
```

An implementation without symbolic links or special files never returns a `SymbolicLink` or `SpecialFile` from
`open`, and throws `Unsupported` from `createSymbolicLink`.

Reading takes `mut FileReader`, as it moves the position in the file. The directory stays `read`; a `mut` reader
consumes that one file and nothing else.

What a handle tells is either fixed for as long as it is open (`identity`, its kind), or asked of the OS on each call
(`currentSize`). There is no record of metadata that could be out of date by the time it is read.
Permissions and timestamps are left out: permissions are not portable, and the standard library has no time type yet.

**Closing.** The destructor closes the handle and ignores errors; reference counting runs it at a predictable point.
`close()` throws, so code that has to know whether a write made it (a full disk, NFS) calls it. Calls after `close()`
throw. Once there are closures, a helper like `dir.writing(path) { w -> ... }` can close and report on its own.

## Byte streams

```
package emerge.std.io

// may or may not be tokens, like PrintStream
export interface ByteSource {
    // fills at most target.size bytes and returns how many it read; 0 at the end
    export fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord
}

export interface ByteSink {
    export fn write(self: mut _, data: read Array<S8>)    // writes all of it
    export fn flush(self: mut _)
}

// a token exactly when the sink is one; println for a FileWriter
export class Utf8PrintStream<S : mut ByteSink> : PrintStream { ... }
```

`write` doesn't take its data as `borrow`: an implementation that writes in parts keeps a slice of it while it
does, and taking a slice captures the array.

`StandardOut`, `StandardError` and `StandardIn` are unique classes in `emerge.std.io`, a `PrintStream` and a
`ByteSource`. Like `FileSystem`, they forward each call to a function in the platform module's `emerge.platform.io`
package that takes the token; on Linux, that writes to or reads from the file descriptor, unbuffered.
`FileDescriptorPrintStream`, a `Utf8PrintStream` over a sink to a file descriptor, stays in the Linux implementation
of the platform module, as the LLVM backend constructs it by name for the stream that panics are printed to.

## Errors

```
package emerge.std.fs

export class FileSystemException : IOException {
    export kind: FileSystemErrorKind = init
    export path: String = init           // for the message
    export detail: String = init         // for the message: "errno 2", "S3 NoSuchKey", ...
}

export typealias FileSystemErrorKind = NotFound | AlreadyExists | PermissionDenied
    | NotADirectory | IsADirectory | NotARegularFile | IsASymbolicLink
    | DirectoryNotEmpty | DirectoryRemoved | CrossDevice | InvalidName | Unsupported | Other

export fn describe(kind: FileSystemErrorKind) -> String                     // "not found", ...
export fn isFileSystemError(e: Throwable, kind: FileSystemErrorKind) -> Bool
```

`catch` takes every throwable that is no `Error`, so code that expects one kind tells it with `isFileSystemError`
and throws the rest on:

```
try {
    cwd.deleteTree(RelativePath.parse("build"))
} catch e {
    if not isFileSystemError(e, NotFound) {
        throw e
    }
}
```

`DirectoryRemoved` is what an operation on a handle to a deleted directory fails with: the handle stays valid, but
nothing can be created in it. `Unsupported` is what an implementation throws for an operation it cannot do in one
step, or at all.

A `FileSystemException` says something about the objects. Failures of the way to them (a timeout, a connection
that broke, throttling) are other `IOException`s, and every operation of a `Directory` may throw them.

## Convenience

Plain emerge on top of the interfaces, in `emerge.std.fs`:

```
export fn readBytes(self: read Directory, path: RelativePath) -> own Array<S8>
export fn readText(self: read Directory, path: RelativePath) -> String         // throws on invalid UTF-8
export fn readLines(self: read Directory, path: RelativePath) -> own Array<String>
export fn writeBytes(self: mut Directory, path: RelativePath, data: read Array<S8>, mode: WriteMode)
export fn writeText(self: mut Directory, path: RelativePath, text: String, mode: WriteMode)
export fn writeAtomically(self: mut Directory, path: RelativePath, data: read Array<S8>)
export fn deleteTree(self: mut Directory, path: RelativePath)
export fn moveByCopying(self: mut Directory, from: RelativePath, borrow target: mut Directory, to: RelativePath)
```

* `readBytes` reads to the end of the file and never relies on its size, which can change while it reads.
  It, `readText` and `readLines` are built on the functions of the same names in `emerge.std.io`, which read any
  `ByteSource` to its end, e.g. the standard input.
* `readLines` splits on `\n` and leaves out a `\r` before it; a line end at the end of the file doesn't start
  another line. It stands in for a range over the lines of a stream, which `foreach` couldn't go over (see
  `entries()`).
* `writeAtomically` opens the parent directory of `path` once, writes to `.<name>.<n>.tmp` next to the target,
  opened with `CreateNew` (the next `n` on `AlreadyExists`), `sync`s and closes it, `rename`s it over the target with
  `ReplaceExisting`, and `sync`s the directory. Readers see the old content or the new one, never a part. If anything
  fails, it deletes the temporary file.
* `deleteTree` goes down through handles: it opens `path` with `subdirectoryMut`, recurses into every name in it, and
  then calls `deleteDirectory(path)`; where `path` is no directory or a symbolic link, it calls `deleteFile(path)`.
  It never builds a path string and never follows a symbolic link, so it cannot be redirected out of the tree
  (CVE-2022-21658 was that bug in Rust's `remove_dir_all`). It doesn't open files to tell their kind, so it also
  deletes files it couldn't read. A name that goes away while it works is no error.
* `moveByCopying` copies to the target with `CreateNew`, `sync`s, and deletes the source. It works across file
  systems and implementations, and is not atomic: a failure in between leaves both, and readers can see both. The
  name says so.

These are top-level functions with a `self` parameter, like `println` today: interfaces cannot have implementations,
and they do the same for every implementation.

## Other implementations of `Directory`

Any code can implement `Directory`. An implementation gets its authority from what it holds, as every token does:
constructing one grants nothing. It is not obtained from `FileSystem`, which stands for the file system of the local
OS and nothing else. An S3 bucket, for example:

```
World ──take──▶ Network                              (unique; not designed yet)
                   │
                   ▼
               S3Client(network, credentials)        a token: holds the network
                   │
                   ▼
               S3Directory(client, bucket)           a token: holds the client
```

```
export token class S3Directory : Directory {
    private client: Cell<mut S3Client> = init     // requests need the client as mut, also from read methods
    private bucket: String = init
    private prefix: RelativePath? = init

    export constructor(client: mut S3Client, bucket: String) { ... }
    ...
}
```

**`read` through a `Cell`.** Sending a `GET` or a `LIST` writes to a socket. Through a `read S3Directory`, a client
held in a plain field would be `read` as well, so the implementation keeps it in a `Cell`. That its `read` functions
only send requests that observe is up to its author, which is the case [tokens.md](tokens.md#what-they-do-not-guarantee)
describes: there is no way to offer `read` and `mut` to the users of a library without trusting its author on it.
Read-only credentials go well with handing out the directory as `read Directory`.

**Meeting the contract.** Every implementation follows [the three rules](#the-idea). How S3 does:

| what the API promises                         | S3                                                                                                     |
|-----------------------------------------------|--------------------------------------------------------------------------------------------------------|
| a `Directory` is the directory, not its name  | S3 has no directories, only prefixes of keys, and nothing can be renamed: there is nothing to follow. A bucket that is deleted and created again under its name is not told apart |
| a `FileReader` reads one object               | it pins the version it saw first, and sends every ranged `GET` with `If-Match: <ETag>`; it never mixes two versions |
| `CreateNew`                                   | a conditional `PUT` with `If-None-Match: *`                                                            |
| `Truncate`                                    | a `PUT` that replaces the object                                                                      |
| `Append`                                      | `Unsupported`                                                                                         |
| a `FileWriter`                                | a multipart upload, completed on `close()`: every write is atomic                                      |
| `createDirectory`                             | `Unsupported`, or an empty object named `<prefix>/` where that convention is wanted                    |
| `rename`, `moveTo`                            | `Unsupported`: S3 can only copy and delete. `moveByCopying` does that, and says so                     |
| `createSymbolicLink`                          | `Unsupported`; `open` never returns a `SymbolicLink` or a `SpecialFile`                               |
| `sync`                                        | nothing to do: a completed request is durable                                                         |
| `identity()`                                  | bucket, key and version id                                                                             |
| `moveTo` with a target of another kind        | `CrossDevice`                                                                                          |

An in-memory implementation lets the tests of code that uses files run without a file system. It is a token class
like any other implementation, as `Directory` is a token interface.

## Example

```
fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    fs = FileSystem.take(world)!!

    config = fs.directory("/etc/puzzles")                    // read: nothing below can be changed
    credentials = S3Credentials.parse(config.readText(RelativePath.parse("s3.ini")))
    s3 = S3Client(Network.take(world)!!, credentials)        // Network: not designed yet

    local: read Directory = fs.directory("inputs")
    archive: read Directory = S3Directory(s3, "puzzle-archive")

    input = RelativePath.parse("day1.txt")
    stdout.println(solve(local.readText(input)).toString())
    stdout.println(solve(archive.readText(input)).toString())
    stdout.println(countFiles(archive).toString())           // the same code for both
}

fn solve(input: String) -> S32 { ... }                       // no token in the signature: no effects
```

`FileSystem` and the convenience functions are imported with `import emerge.std.fs.*`. `S3Client`, `S3Credentials` and `S3Directory` would be a library, not part of the standard library.

## Linux implementation of the platform module

In the platform module's `emerge.platform.fs` package for the Linux targets, on top of bindings in
`emerge.linux.libc`.

* A `Directory` holds a file descriptor opened with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`. Every operation on it is a
  `*at` system call on that descriptor.
* `FileSystem.directory(path)`, through `openDirectory`, is one `open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC)`. Whether the name is a
  directory is checked by the same call that opens it (`ENOTDIR`), not before.
* Resolving a `RelativePath` walks the components: each but the last is opened with
  `openat(..., O_RDONLY | O_DIRECTORY | O_NOFOLLOW)` relative to the one before, and the operation acts on the last
  one relative to the directory that holds it. That works on every kernel; `openat2` with
  `RESOLVE_NO_SYMLINKS | RESOLVE_BENEATH` would do the walk in one call from Linux 5.6 on.
* `O_DIRECTORY | O_NOFOLLOW` fails with `ENOTDIR` on a symbolic link, as on any other non-directory. To tell the two
  apart for the error, the implementation asks `fstatat(..., AT_SYMLINK_NOFOLLOW)` afterwards. That answer can be out of
  date, but it only chooses between `NotADirectory` and `IsASymbolicLink`.
* `open(path)` opens with `O_PATH | O_NOFOLLOW` and `fstat`s the descriptor:
  * a directory or a regular file is reopened through `/proc/self/fd/<n>` with `O_RDONLY` (and `O_DIRECTORY`),
    which reopens the same inode and does not look the name up again. Without `/proc`, it opens the name with
    `O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY` instead and checks the result with `fstat`;
  * a symbolic link keeps the `O_PATH` descriptor; `target()` is `readlinkat(fd, "")`;
  * anything else keeps the `O_PATH` descriptor as a `SpecialFile`. A device is never opened for real, which can
    have effects of its own.
* `openForReading` opens with `O_RDONLY | O_NONBLOCK | O_NOFOLLOW | O_NOCTTY`, `fstat`s, rejects anything but a
  regular file with `NotARegularFile`, and clears `O_NONBLOCK`. `O_NONBLOCK` is there so that opening a FIFO does
  not block until someone writes to it.
* `openForWriting` with `CreateNew` is `O_CREAT | O_EXCL | O_NOFOLLOW`. With `Truncate` and `Append` it opens
  without `O_TRUNC`, `fstat`s, rejects what is no regular file, and then calls `ftruncate` for `Truncate`, so
  nothing is truncated before it is known to be a regular file.
* `deleteFile` is `unlinkat(fd, name, 0)`, `deleteDirectory` is `unlinkat(fd, name, AT_REMOVEDIR)`.
* `rename` and `moveTo` are `renameat2`, with `RENAME_NOREPLACE` for `FailIfExists`. `EXDEV` becomes `CrossDevice`.
* `createDirectory` is `mkdirat` followed by `openat(..., O_DIRECTORY | O_NOFOLLOW)`.
* `entries()` reads with `getdents64` on a descriptor of its own, opened with `openat(fd, ".")`: a `dup` would share
  the position in the directory with the handle.
* `identity()` returns a platform module implementation of `FileIdentity`, holding `st_dev` and `st_ino` from `fstat`.
* `sync()` is `fsync`.
* A `PathComponent` holds the bytes of the name as they are.
* `errno` values map to `FileSystemErrorKind`; `ELOOP` from `O_NOFOLLOW` becomes `IsASymbolicLink`.
* `ENOENT` from creating something in a deleted directory becomes `DirectoryRemoved`. A deleted directory has a link
  count of 0, but not on every file system (virtiofs reports 2), so the implementation also lists it: that fails with
  `ENOENT` for a deleted directory on all of them.
* The libc functions are declared in `emerge.linux.libc`. `openat` and `fcntl` are variadic in C and are declared with
  a fixed last parameter, which the x86_64 calling convention allows. `read` and `close` are keywords or common
  member names in emerge, so they are bound as `readFromFd` and `closeFd`.
* Every name and path is passed to libc as an `emerge.ffi.c.CString`: the bytes and a NUL, checked for NUL inside
  when it is constructed. `PathComponent` and `LinkTarget` contain no NUL by their own rules; a native path given to
  `FileSystem` that contains one fails with `InvalidName`. A `CString` is not part of the portable API: the NUL is
  what C needs, not part of the name, and other implementations of `Directory` have no use for it.

## Where it is implemented

| what                                                       | where                                                                 |
|------------------------------------------------------------|-----------------------------------------------------------------------|
| `ByteSource`, `ByteSink`, `Utf8PrintStream`                | `stdlib/std/io/bytes.em`                                              |
| paths, errors, handle interfaces, convenience functions    | `stdlib/std/fs`                                                       |
| `FileSystem`                                               | `stdlib/std/fs/FileSystem.em`                                         |
| the Linux implementations                                  | `../llvm-backend/src/main/emerge-platform-linux/fs/FileSystem.em`     |
| the standard streams                                       | `stdlib/std/io/standardStreams.em`                                    |
| their Linux implementations                                | `../llvm-backend/src/main/emerge-platform-linux/io/standardStreams.em`, `fd_streams.em` |
| the libc bindings                                          | `llvm-backend/src/main/emerge-linux-libc/files.em`, `errno.em`        |
| `CString`                                                  | `llvm-backend/src/main/emerge-ffi-c/strings.em`                       |
| declarations for the frontend                              | `backend-api/src/main/emerge/noop-backend-platform/fs/FileSystem.em`  |

The integration test program `integration-tests/programs/files` works below a directory it creates in its working
directory, prints what it observes, and removes the directory with `deleteTree`. It also checks that every
descriptor it opened is closed by the end, by counting the entries of `/proc/self/fd`.

## Known gaps

Accepted for the first version:

* **`createDirectory` is two calls.** Between `mkdirat` and `openat`, whoever can write to the parent can put
  another directory in its place, and the handle is to that one. Linux has no call that creates a directory and
  opens it.
* **Deleting by name hits whatever has the name at that instant.** `unlinkat` is atomic, but POSIX cannot delete
  the object behind a handle. `deleteTree` cannot be led out of the tree, but it can remove an object that was put
  in place of one it looked at. Whoever can do that could have deleted it anyway.
* **Symbolic links inside the directory are rejected too**, though following them would be safe as long as the
  result stays below the directory.
* **An error on closing in the destructor is lost.** A warning in debug builds about a writer that was not closed
  explicitly might be worth it.
* **`entries()` reads all names into memory**, see [directories](#directories).
* **A `when` over an `Entry` needs an `else` branch**, see [directories](#directories).
* **`writeAtomically` leaves its temporary file behind if the process dies** before the rename. The next call picks
  another name.

## Left for later

* Following symbolic links that stay below the directory, as an opt-in mode (`RESOLVE_BENEATH`).
* A listing and a range over the lines of a stream that read as they go, once `foreach` can go over a range that
  changes as it is read.
* `openat2` to resolve a path in one call.
* Random access: a handle with `readAt(self: read _, ...)` (`pread`) and `writeAt(self: mut _, ...)`.
* Timestamps, once there is a time type; permissions, as target-specific API.
* A temporary directory from `FileSystem`, and `O_TMPFILE` for `writeAtomically`.
* Helpers that close a writer and report on their own, once there are closures.
* An in-memory `Directory` in the standard library, for tests.
* A `Network` token, which an `S3Client` and the like need to get their authority from.
* An `OsString`: a string as the target OS stores it, raw bytes on Linux and UTF-16 on Windows, with the `toString()`,
  `toDisplayString()`, equality and hashing that `PathComponent` and `LinkTarget` now have each. `FileSystem` would
  take native paths as one, so that a path that is no valid UTF-8 can be opened, and `PathComponent` and
  `LinkTarget` would each hold one. It is worth adding together with command line arguments and environment
  variables, which are such strings as well, and the usual source of native paths.
* Windows and macOS: [file-io-windows-macos.md](file-io-windows-macos.md).

## Decided against

* **A `FileSystem` token with paths as values, like Java NIO.** Every function that touches one file could touch
  every file, and `read FileSystem` would read `~/.ssh`. That is close to the authority of `World`. `FileSystem`
  still exists, as the root that directories come from.
* **`exists(path)`, `metadata(path)` and records of metadata.** Their answers are out of date when they arrive, and
  invite checking before acting. Opening and handling the error is atomic; facts come from handles.
* **One `delete` for files and directories.** It has to pick `unlink` or `rmdir` on what it found, and what it found
  can have changed.
* **Resolving `..` lexically.** It is wrong where a component is a symbolic link, and on the file system it leads
  out of the directory.
* **An absolute path type in the portable API.** What is absolute differs between target operating systems, and only
  `FileSystem` needs one.
* **The kind of an entry in the listing.** It is a claim about a name; `open` tells the kind from a handle.
* **`FileSystem` handing out directories that are not on the local file system** (an S3 bucket, a share reached
  through an API). It would grant authority over things it does not stand for; those directories are constructed
  from what reaches them.
* **Emulating an operation that cannot be done in one step**, such as `rename` on S3 by copying and deleting. It is
  `Unsupported` instead, and `moveByCopying` is there for whoever accepts the risk.
* **A `FileIdentity` class that only the platform module can construct.** Other implementations need identities of
  their own.
* **Following symbolic links in `Directory` methods (in the first version).** It needs `RESOLVE_BENEATH` or an
  equivalent on every target to not leave the directory; without following, nothing can leave it.
