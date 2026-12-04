package emerge.std.fs

import emerge.std.collections.ArrayList

// @return all the bytes of the regular file [path]; reads to its end, and doesn't rely on its size, which can change
// while it reads
export fn readBytes(self: read Directory, path: RelativePath) -> own Array<S8> {
    reader = self.openForReading(path)
    var buffer: mut Array<S8> = Array.new::<S8>(4096, 0 as S8)
    var length: UWord = 0
    while true {
        if length == buffer.size {
            bigger: own _ = Array.new::<S8>(buffer.size * 2, 0 as S8)
            Array.copy(buffer, 0, bigger, 0, length)
            set buffer = bigger
        }
        nRead = reader.readInto(buffer.slice(length, buffer.size))
        if nRead == 0 {
            break
        }
        set length = length + nRead
    }
    reader.close()

    result: own _ = Array.new::<S8>(length, 0 as S8)
    Array.copy(buffer, 0, result, 0, length)
    return result
}

// @return the content of the regular file [path]
// @throws InvalidUtf8Exception if it isn't valid UTF-8
export fn readText(self: read Directory, path: RelativePath) -> String = String.fromUtf8(self.readBytes(path))

// @return the lines of the regular file [path], without their ends ("\n" or "\r\n"). A line end at the end of the file
// ends the last line and doesn't start another one.
// @throws InvalidUtf8Exception if it isn't valid UTF-8
export fn readLines(self: read Directory, path: RelativePath) -> own Array<String> {
    bytes: const _ = self.readBytes(path)
    lines: mut _ = ArrayList::<String>()
    var lineStart: UWord = 0
    var index: UWord = 0
    while index < bytes.size {
        if bytes[index] == LINE_FEED {
            var lineEnd = index
            if lineEnd > lineStart and bytes[lineEnd - 1] == CARRIAGE_RETURN {
                set lineEnd = lineEnd - 1
            }
            lines.append(String.fromUtf8(bytes.slice(lineStart, lineEnd)))
            set lineStart = index + 1
        }
        set index = index + 1
    }
    if lineStart < bytes.size {
        lines.append(String.fromUtf8(bytes.slice(lineStart, bytes.size)))
    }
    return lines.copyToArray()
}

// writes [data] to the regular file [path], opened with [mode], and closes it
export fn writeBytes(self: mut Directory, path: RelativePath, data: read Array<S8>, mode: WriteMode) {
    writer = self.openForWriting(path, mode)
    writer.write(data)
    writer.close()
}

// writes the UTF-8 encoding of [text] to the regular file [path], opened with [mode], and closes it
export fn writeText(self: mut Directory, path: RelativePath, text: String, mode: WriteMode) {
    self.writeBytes(path, text.utf8Data, mode)
}

// Replaces the content of the regular file [path] with [data], or creates it, such that readers see either the old
// content or the new one, never a part. It writes to a new file next to it, makes that durable and renames it over
// [path].
export fn writeAtomically(self: mut Directory, path: RelativePath, data: read Array<S8>) {
    parentPath = path.parent()
    if isNull(parentPath) {
        writeAtomicallyIn(self, path.fileName(), data)
    } else {
        writeAtomicallyIn(self.subdirectoryMut(parentPath), path.fileName(), data)
    }
}

private fn writeAtomicallyIn(borrow directory: mut Directory, name: PathComponent, data: read Array<S8>) {
    var attempt: U32 = 0
    var tempName = temporaryNameFor(name, attempt)
    var writer = createOrNull(directory, tempName)
    while isNull(writer) {
        set attempt = attempt + 1
        set tempName = temporaryNameFor(name, attempt)
        set writer = createOrNull(directory, tempName)
    }

    try {
        writer!!.write(data)
        writer!!.sync()
        writer!!.close()
        directory.rename(tempName, RelativePath.of(name), ReplaceExisting)
    } catch e {
        try {
            directory.deleteFile(tempName)
        } catch ignored {}
        throw e
    }
    directory.sync()
}

// removes [path], and if it is a directory, everything below it. It goes down through handles and never follows a
// symbolic link, so it cannot be led out of the tree. Names that go away while it works are no error.
export fn deleteTree(self: mut Directory, path: RelativePath) {
    subdirectory: mut Directory? = subdirectoryOrNull(self, path)
    if isNull(subdirectory) {
        self.deleteFile(path)
        return
    }

    foreach name in subdirectory.entries() {
        try {
            subdirectory.deleteTree(RelativePath.of(name))
        } catch e {
            if not isFileSystemError(e, NotFound) {
                throw e
            }
        }
    }
    self.deleteDirectory(path)
}

// Copies the regular file [from] to [to] in [target], which must not exist, makes the copy durable, and deletes
// [from]. It works across file systems and implementations of Directory, and is not atomic: a failure in between
// leaves both, and readers can see both.
export fn moveByCopying(self: mut Directory, from: RelativePath, borrow target: mut Directory, to: RelativePath) {
    reader = self.openForReading(from)
    writer = target.openForWriting(to, CreateNew)
    buffer: mut _ = Array.new::<S8>(65536, 0 as S8)
    while true {
        nRead = reader.readInto(buffer)
        if nRead == 0 {
            break
        }
        writer.write(buffer.slice(0, nRead))
    }
    writer.sync()
    writer.close()
    reader.close()
    self.deleteFile(from)
}

private LINE_FEED: S8 = 10
private CARRIAGE_RETURN: S8 = 13
private DOT: S8 = 46

// @return null if something has the name [path] already
private fn createOrNull(borrow directory: mut Directory, path: RelativePath) -> own FileWriter? {
    try {
        return directory.openForWriting(path, CreateNew)
    } catch e {
        if isFileSystemError(e, AlreadyExists) {
            return null
        }
        throw e
    }
}

// @return null if [path] names something other than a directory
private fn subdirectoryOrNull(borrow directory: mut Directory, path: RelativePath) -> own Directory? {
    try {
        return directory.subdirectoryMut(path)
    } catch e {
        if isFileSystemError(e, NotADirectory) or isFileSystemError(e, IsASymbolicLink) {
            return null
        }
        throw e
    }
}

// ".<name>.<attempt>.tmp"
private fn temporaryNameFor(name: PathComponent, attempt: U32) -> own RelativePath {
    suffix = ("." + attempt.toString() + ".tmp").utf8Data
    bytes: own _ = Array.new::<S8>(1 + name.bytes.size + suffix.size, DOT)
    Array.copy(name.bytes, 0, bytes, 1, name.bytes.size)
    Array.copy(suffix, 0, bytes, 1 + name.bytes.size, suffix.size)
    return RelativePath.of(PathComponent.ofBytes(bytes))
}
