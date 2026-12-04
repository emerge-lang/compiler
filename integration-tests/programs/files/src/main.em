package files

import emerge.platform.{StandardOut, StandardIn, World, FileSystem}
import emerge.std.io.PrintStream
import emerge.std.fs.*

// "f", then a byte that cannot start a UTF-8 sequence
NOT_UTF8: Array<S8> = [102, -1]

// "a", NUL, "b": valid UTF-8, and no valid path
WITH_NUL: Array<S8> = [97, 0, 98]

fn path(str: String) -> own RelativePath = RelativePath.parse(str)

// the kind of a FileSystemException; any other throwable is a bug in the test, and propagates
fn kindOf(e: Throwable) -> String {
    if e is FileSystemException {
        return describe(e.kind)
    }
    return "BUG: unexpected " + (e.message ?: "throwable")
}

fn describeEntry(entry: Entry) -> String = when entry {
    is FileReader -> "a regular file"
    is Directory -> "a directory"
    is SymbolicLink -> "a symbolic link to " + entry.target().toDisplayString()
    is SpecialFile -> "a special file"
    else -> "BUG: none of the kinds"
}

fn contains(names: read Array<PathComponent>, name: String) -> Bool {
    wanted = PathComponent.of(name)
    foreach candidate in names {
        if candidate == wanted {
            return true
        }
    }
    return false
}

fn writingAndReading(borrow log: mut PrintStream, borrow root: mut Directory) {
    root.writeText(path("a.txt"), "hello\nworld\n", CreateNew)
    foreach line in root.readLines(path("a.txt")) {
        log.println("line: " + line)
    }

    try {
        root.writeText(path("a.txt"), "again", CreateNew)
        log.println("BUG: CreateNew replaced a file")
    } catch e {
        log.println("CreateNew on an existing file: " + kindOf(e))
    }

    root.writeText(path("a.txt"), "again\r\n", Append)
    lines = root.readLines(path("a.txt"))
    log.println("lines after Append: " + lines.size.toString() + ", the last is " + lines[2])

    root.writeText(path("a.txt"), "short", Truncate)
    log.println("after Truncate: " + root.readText(path("a.txt")))

    reader = root.openForReading(path("a.txt"))
    log.println("current size: " + reader.currentSize().toString())
    reader.close()
    try {
        reader.readInto(Array.new::<S8>(10, 0 as S8))
        log.println("BUG: read from a closed reader")
    } catch e {
        log.println("reading after close: " + kindOf(e))
    }

    big: mut _ = Array.new::<S8>(10000, 120 as S8)
    root.writeBytes(path("big.bin"), big, CreateNew)
    log.println("read back " + root.readBytes(path("big.bin")).size.toString() + " bytes")
    root.deleteFile(path("big.bin"))
}

fn directories(borrow log: mut PrintStream, borrow root: mut Directory) {
    sub = root.createDirectory(path("sub"))
    sub.writeText(path("b.txt"), "in sub", CreateNew)
    log.println("through a path: " + root.readText(path("sub/b.txt")))
    log.println("through the handle: " + sub.readText(path("b.txt")))

    names = root.entries()
    log.println("entries: " + names.size.toString() + ", a.txt: " + contains(names, "a.txt").toString() + ", sub: " + contains(names, "sub").toString())

    try {
        root.openForReading(path("missing.txt"))
        log.println("BUG: opened a missing file")
    } catch e {
        log.println("a missing file: " + kindOf(e))
    }
    try {
        root.openForReading(path("missing/b.txt"))
        log.println("BUG: opened below a missing directory")
    } catch e {
        log.println("below a missing directory: " + kindOf(e))
    }
    try {
        root.openForReading(path("sub"))
        log.println("BUG: opened a directory for reading")
    } catch e {
        log.println("a directory for reading: " + kindOf(e))
    }
    try {
        root.subdirectory(path("a.txt"))
        log.println("BUG: opened a file as a directory")
    } catch e {
        log.println("a file as a directory: " + kindOf(e))
    }
    try {
        root.subdirectory(path("a.txt/x"))
        log.println("BUG: went through a file")
    } catch e {
        log.println("through a file: " + kindOf(e))
    }

    // the handle is the directory, not its name
    moving = root.createDirectory(path("moving"))
    root.rename(path("moving"), path("moved"), FailIfExists)
    moving.writeText(path("inside.txt"), "followed the rename", CreateNew)
    log.println("after a rename of the directory: " + root.readText(path("moved/inside.txt")))

    removed = root.createDirectory(path("removed"))
    root.deleteDirectory(path("removed"))
    try {
        removed.createDirectory(path("x"))
        log.println("BUG: created something in a removed directory")
    } catch e {
        log.println("creating in a removed directory: " + kindOf(e))
    }
}

fn names(borrow log: mut PrintStream) {
    try {
        RelativePath.parse("../outside")
        log.println("BUG: parsed ..")
    } catch e {
        log.println("'..': " + kindOf(e))
    }
    try {
        RelativePath.parse("/etc")
        log.println("BUG: parsed an absolute path")
    } catch e {
        log.println("an absolute path: " + kindOf(e))
    }
    log.println("'a//./b/' is " + RelativePath.parse("a//./b/").toString())
}

fn symbolicLinks(borrow log: mut PrintStream, borrow root: mut Directory) {
    root.createSymbolicLink(path("link"), LinkTarget.of("a.txt"))
    root.createSymbolicLink(path("sublink"), LinkTarget.of("sub"))
    log.println("link: " + describeEntry(root.open(path("link"))))
    try {
        root.openForReading(path("link"))
        log.println("BUG: followed a symbolic link")
    } catch e {
        log.println("reading through a link: " + kindOf(e))
    }
    try {
        root.readText(path("sublink/b.txt"))
        log.println("BUG: followed a symbolic link to a directory")
    } catch e {
        log.println("a path through a link: " + kindOf(e))
    }
    try {
        root.subdirectory(path("sublink"))
        log.println("BUG: opened a symbolic link as a directory")
    } catch e {
        log.println("a link as a directory: " + kindOf(e))
    }

    // a target is stored as it is: it can point anywhere, and need not be UTF-8
    root.createSymbolicLink(path("up"), LinkTarget.of("../outside"))
    log.println("up: " + describeEntry(root.open(path("up"))))
    notUtf8 = LinkTarget.ofBytes(NOT_UTF8)
    root.createSymbolicLink(path("binary"), notUtf8)
    binary = root.open(path("binary"))
    if binary is SymbolicLink {
        target = binary.target()
        log.println("a target that isn't UTF-8: " + target.toDisplayString() + ", as a String: " + (target.toString() ?: "null") + ", read back unchanged: " + (target == notUtf8).toString())
    }
    try {
        LinkTarget.of("")
        log.println("BUG: an empty link target")
    } catch e {
        log.println("an empty link target: " + kindOf(e))
    }
    root.deleteFile(path("up"))
    root.deleteFile(path("binary"))
    root.deleteFile(path("link"))
    root.deleteFile(path("sublink"))
    log.println("links deleted, a.txt is still " + root.readText(path("a.txt")))
}

fn opening(borrow log: mut PrintStream, borrow root: mut Directory, borrow fs: read FileSystem) {
    log.println("a.txt: " + describeEntry(root.open(path("a.txt"))))
    log.println("sub: " + describeEntry(root.open(path("sub"))))
    log.println("/dev/null: " + describeEntry(fs.directory("/dev").open(path("null"))))

    first = root.openForReading(path("a.txt"))
    second = root.open(path("a.txt"))
    other = root.openForReading(path("sub/b.txt"))
    if second is FileReader {
        log.println("the same file twice: " + (first.identity() == second.identity()).toString())
    }
    log.println("two files: " + (first.identity() == other.identity()).toString())
    log.println("a directory opened twice: " + (root.subdirectory(path("sub")).identity() == root.subdirectory(path("sub")).identity()).toString())
}

fn renaming(borrow log: mut PrintStream, borrow root: mut Directory) {
    root.rename(path("a.txt"), path("c.txt"), ReplaceExisting)
    log.println("renamed: " + root.readText(path("c.txt")))
    root.writeText(path("d.txt"), "d", CreateNew)
    try {
        root.rename(path("d.txt"), path("c.txt"), FailIfExists)
        log.println("BUG: FailIfExists replaced a file")
    } catch e {
        log.println("FailIfExists onto a file: " + kindOf(e))
    }
    root.rename(path("d.txt"), path("c.txt"), ReplaceExisting)
    log.println("replaced: " + root.readText(path("c.txt")))
    try {
        root.rename(path("missing.txt"), path("x.txt"), ReplaceExisting)
        log.println("BUG: renamed a missing file")
    } catch e {
        log.println("renaming a missing file: " + kindOf(e))
    }

    sub = root.subdirectoryMut(path("sub"))
    root.moveTo(path("c.txt"), sub, path("c.txt"), FailIfExists)
    log.println("moved: " + sub.readText(path("c.txt")))
}

fn deleting(borrow log: mut PrintStream, borrow root: mut Directory) {
    try {
        root.deleteDirectory(path("sub"))
        log.println("BUG: deleted a directory that isn't empty")
    } catch e {
        log.println("deleting a directory that isn't empty: " + kindOf(e))
    }
    try {
        root.deleteFile(path("sub"))
        log.println("BUG: deleted a directory as a file")
    } catch e {
        log.println("deleting a directory as a file: " + kindOf(e))
    }
    try {
        root.deleteDirectory(path("sub/b.txt"))
        log.println("BUG: deleted a file as a directory")
    } catch e {
        log.println("deleting a file as a directory: " + kindOf(e))
    }
}

fn atomicWrites(borrow log: mut PrintStream, borrow root: mut Directory) {
    root.writeAtomically(path("sub/atomic.txt"), "first".utf8Data)
    root.writeAtomically(path("sub/atomic.txt"), "second".utf8Data)
    log.println("written atomically: " + root.readText(path("sub/atomic.txt")))
    log.println("entries of sub: " + root.subdirectory(path("sub")).entries().size.toString())

    sub = root.subdirectoryMut(path("sub"))
    sub.moveByCopying(path("atomic.txt"), root, path("copied.txt"))
    log.println("copied: " + root.readText(path("copied.txt")) + ", the original is gone: " + (not contains(sub.entries(), "atomic.txt")).toString())
}

fn rootToken(borrow log: mut PrintStream, borrow fs: read FileSystem) {
    readOnly: read Directory = fs.directory("files-test")
    log.println("through a read directory: " + readOnly.readText(path("copied.txt")))
    try {
        fs.directory("files-test/copied.txt")
        log.println("BUG: opened a file as a directory")
    } catch e {
        log.println("a native path to a file: " + kindOf(e))
    }
    try {
        fs.directory("/files-test-that-does-not-exist")
        log.println("BUG: opened a missing directory")
    } catch e {
        log.println("a missing native path: " + kindOf(e))
    }
    try {
        fs.directory(String.fromUtf8(WITH_NUL))
        log.println("BUG: opened a native path with NUL")
    } catch e {
        log.println("a native path with NUL: " + kindOf(e))
    }
    log.println("roots: " + fs.roots()[0])
}

// the number of file descriptors the process has open
fn openDescriptors(borrow fs: read FileSystem) -> UWord = fs.directory("/proc/self/fd").entries().size

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!
    fs = FileSystem.take(world)!!
    cwd = fs.workingDirectoryMut()

    // left over from an earlier run that failed
    try {
        cwd.deleteTree(path("files-test"))
    } catch e {
        if not isFileSystemError(e, NotFound) {
            throw e
        }
    }

    descriptorsBefore = openDescriptors(fs)
    var root: mut Directory = cwd.createDirectory(path("files-test"))
    writingAndReading(stdout, root)
    directories(stdout, root)
    names(stdout)
    symbolicLinks(stdout, root)
    opening(stdout, root, fs)
    renaming(stdout, root)
    deleting(stdout, root)
    atomicWrites(stdout, root)
    rootToken(stdout, fs)

    cwd.deleteTree(path("files-test"))
    set root = cwd
    stdout.println("all descriptors closed: " + (openDescriptors(fs) == descriptorsBefore).toString())
    try {
        cwd.subdirectory(path("files-test"))
        stdout.println("BUG: the tree is still there")
    } catch e {
        stdout.println("after deleteTree: " + kindOf(e))
    }

    stdin = StandardIn.take(world)!!
    stdout.println("read " + stdin.readInto(Array.new::<S8>(10, 0 as S8)).toString() + " bytes from standard input")
}
