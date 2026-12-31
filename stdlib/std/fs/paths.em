package emerge.std.fs

import emerge.std.collections.{ArrayList, copyToArrayOfConst}
import emerge.core.hash.{Hashable, HashState}
import emerge.core.utf8.{getNextCodepointAt, InvalidUtf8Exception}

// One name inside a directory, as the target OS stores it: the raw bytes on Linux. A file name need not be valid
// UTF-8, so this is no String; it can still be used to open the file.
export class PathComponent : const NonToken & Equatable<PathComponent> & Hashable {
    // the name as the target OS stores it; never empty, ".", "..", and never contains "/" or NUL
    export bytes: const Array<S8> = init

    private nothrow constructor {}

    // @throws FileSystemException InvalidName for "", ".", "..", and names that contain "/" or NUL
    export fn of(name: String) -> own PathComponent = PathComponent.ofBytes(name.utf8Data)

    // for implementations of Directory, which get names from the platform module
    // @throws FileSystemException InvalidName, see [of]
    export fn ofBytes(bytes: const Array<S8>) -> own PathComponent {
        problem = componentProblem(bytes)
        if not isNull(problem) {
            throw FileSystemException(InvalidName, displayBytes(bytes), problem)
        }
        return PathComponent(bytes)
    }

    // @return the name, or null if it isn't valid UTF-8
    export fn toString(self) -> String? = utf8OrNull(self.bytes)

    // @return the name, with every byte sequence that isn't valid UTF-8 replaced by U+FFFD; for messages
    export fn toDisplayString(self) -> String = displayBytes(self.bytes)

    export override operator fn equals(self, borrow other: read PathComponent) -> Bool = bytesEqual(self.bytes, other.bytes)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        hashBytes(self.bytes, state)
    }
}

// What a symbolic link points to, as the target OS stores it: the raw bytes on Linux. It need not be valid UTF-8,
// and can be any path, absolute or relative, ".." included: nothing in this package resolves it, so it cannot lead
// out of a directory.
export class LinkTarget : const NonToken & Equatable<LinkTarget> & Hashable {
    // the link target in the target OS's native form; never empty, and never contains NUL
    export bytes: const Array<S8> = init

    private nothrow constructor {}

    // @throws FileSystemException InvalidName for "" and targets that contain NUL
    export fn of(target: String) -> own LinkTarget = LinkTarget.ofBytes(target.utf8Data)

    // for implementations of Directory, which get targets from the platform module
    // @throws FileSystemException InvalidName, see [of]
    export fn ofBytes(bytes: const Array<S8>) -> own LinkTarget {
        if bytes.size == 0 {
            throw FileSystemException(InvalidName, "", "a link target cannot be empty")
        }
        foreach byte in bytes {
            if byte == 0 {
                throw FileSystemException(InvalidName, displayBytes(bytes), "a link target cannot contain NUL")
            }
        }
        return LinkTarget(bytes)
    }

    // @return the target, or null if it isn't valid UTF-8
    export fn toString(self) -> String? = utf8OrNull(self.bytes)

    // @return the target, with every byte sequence that isn't valid UTF-8 replaced by U+FFFD; for messages
    export fn toDisplayString(self) -> String = displayBytes(self.bytes)

    export override operator fn equals(self, borrow other: read LinkTarget) -> Bool = bytesEqual(self.bytes, other.bytes)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        hashBytes(self.bytes, state)
    }
}

// One or more path components. It always stays below the directory it is resolved against: it cannot be absolute,
// and has no "..".
export class RelativePath : const NonToken & Equatable<RelativePath> & Hashable {
    // never empty
    export components: const Array<PathComponent> = init

    private nothrow constructor {}

    // splits [str] on "/". Empty components and "." are left out: "a//./b/" is "a/b".
    // @throws FileSystemException InvalidName if [str] is absolute, contains "..", NUL, or no component at all
    export fn parse(str: String) -> own RelativePath {
        bytes = str.utf8Data
        if bytes.size > 0 and bytes[0] == SLASH {
            throw FileSystemException(InvalidName, str, "an absolute path is no relative path")
        }

        components: mut _ = ArrayList::<PathComponent>()
        var start: UWord = 0
        var index: UWord = 0
        while index <= bytes.size {
            if index == bytes.size or bytes[index] == SLASH {
                part = bytes[start..<index]
                if part.size > 0 and not isSingleDot(part) {
                    if isDoubleDot(part) {
                        throw FileSystemException(InvalidName, str, "'..' can lead out of the directory")
                    }
                    problem = componentProblem(part)
                    if not isNull(problem) {
                        throw FileSystemException(InvalidName, str, problem)
                    }
                    components.append(PathComponent(part))
                }
                set start = index + 1
            }
            set index = index + 1
        }

        if components.size == 0 {
            throw FileSystemException(InvalidName, str, "names no file")
        }

        return RelativePath(components.copyToArrayOfConst())
    }

    export fn of(name: PathComponent) -> own RelativePath = RelativePath(Array.new::<PathComponent>(1, name))

    // [self] with the components of [other] appended
    export operator fn divideBy(self, other: RelativePath) -> own RelativePath {
        combined: own _ = Array.new::<PathComponent>(self.components.size + other.components.size, self.components[0])
        Array.copy(self.components, 0, combined, 0, self.components.size)
        Array.copy(other.components, 0, combined, self.components.size, other.components.size)
        return RelativePath(combined)
    }

    // [self] with the components of [other], parsed with [parse], appended
    export operator fn divideBy(self, other: String) -> own RelativePath = self.divideBy(RelativePath.parse(other))

    // @return the path without the last component, or null if this has only one
    export get fn parent(self) -> RelativePath? {
        if self.components.size == 1 {
            return null
        }
        return RelativePath(self.components[0..<$ - 1])
    }

    export get fn fileName(self) -> PathComponent = self.components[$ - 1]

    // the components joined with "/", see [PathComponent.toDisplayString]; for messages
    export fn toString(self) -> String {
        var result = self.components[0].toDisplayString()
        foreach index in 1..<self.components.size {
            set result = result + "/" + self.components[index].toDisplayString()
        }
        return result
    }

    export override operator fn equals(self, borrow other: read RelativePath) -> Bool {
        if self.components.size != other.components.size {
            return false
        }
        foreach index in 0..<self.components.size {
            if self.components[index] != other.components[index] {
                return false
            }
        }
        return true
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        foreach component in self.components {
            component.hashInto(state)
        }
        state.addRaw(self.components.size)
    }
}

private SLASH: S8 = 47
private DOT: S8 = 46

// @return why [bytes] cannot be a PathComponent, or null if it can be one
private fn componentProblem(borrow bytes: read Array<S8>) -> String? {
    if bytes.size == 0 {
        return "a name cannot be empty"
    }
    if isSingleDot(bytes) or isDoubleDot(bytes) {
        return "'.' and '..' name no file of their own"
    }
    var index: UWord = 0
    while index < bytes.size {
        byte = bytes.getOrPanic(index)
        if byte == SLASH {
            return "a name cannot contain '/'"
        }
        if byte == 0 {
            return "a name cannot contain NUL"
        }
        set index = index + 1
    }
    return null
}

private nothrow fn isSingleDot(borrow bytes: read Array<S8>) -> Bool = bytes.size == 1 and bytes.getOrPanic(0) == DOT

private nothrow fn isDoubleDot(borrow bytes: read Array<S8>) -> Bool = bytes.size == 2 and bytes.getOrPanic(0) == DOT and bytes.getOrPanic(1) == DOT

private fn bytesEqual(borrow a: read Array<S8>, borrow b: read Array<S8>) -> Bool {
    if a.size != b.size {
        return false
    }
    var index: UWord = 0
    while index < a.size {
        if a.getOrPanic(index) != b.getOrPanic(index) {
            return false
        }
        set index = index + 1
    }
    return true
}

// @return [bytes] as a String, or null if they aren't valid UTF-8
private fn utf8OrNull(bytes: const Array<S8>) -> String? {
    try {
        return String.fromUtf8(bytes)
    } catch e {
        if e is InvalidUtf8Exception {
            return null
        }
        throw e
    }
}

private fn hashBytes(bytes: const Array<S8>, borrow state: mut HashState<*>) {
    foreach byte in bytes {
        state.addRaw(byte.toU8Lossy().toUWord())
    }
    state.addRaw(bytes.size)
}

// [bytes] as a String, with every byte sequence that isn't valid UTF-8 replaced by U+FFFD
private fn displayBytes(bytes: const Array<S8>) -> String {
    try {
        return String.fromUtf8(bytes)
    } catch e {
        if not (e is InvalidUtf8Exception) {
            throw e
        }
    }

    result: mut _ = ArrayList::<S8>()
    var index: UWord = 0
    while index < bytes.size {
        var next: UWord = index + 1
        var valid = true
        try {
            set next = getNextCodepointAt(bytes, index).second ?: bytes.size
        } catch e {
            if not (e is InvalidUtf8Exception) {
                throw e
            }
            set valid = false
        }

        if valid {
            foreach byteIndex in index..<next {
                result.append(bytes[byteIndex])
            }
        } else {
            // U+FFFD
            result.append(-17 as S8)
            result.append(-65 as S8)
            result.append(-67 as S8)
        }
        set index = next
    }

    return String.fromUtf8(result.copyToArrayOfConst())
}
