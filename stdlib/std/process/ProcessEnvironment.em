package emerge.std.process

import emerge.core.range.{EmptyRangeException, SizedRange}
import emerge.platform.{getEnvironmentVariable, removeEnvironmentVariable, setEnvironmentVariable, snapshotEnvironment}
import emerge.std.collections.{Map, MapEntry}
import emerge.std.io.IOException

// The process environment as a live map. Lookup and mutation go through the platform module on every call, so changes made
// by C code and changes made here are visible to each other. Iteration is a snapshot taken by asRange().
export unique class ProcessEnvironment : Map<OsString, OsString> {
    export nothrow constructor {}

    export override operator fn getAtIndex<^m>(self: ^m _, borrow index: OsString) -> ^m OsString? {
        return getEnvironmentVariable(self, index)
    }

    export override operator fn setAtIndex(self: mut _, index: OsString, value: OsString) -> OsString? {
        previous = getEnvironmentVariable(self, index)
        setEnvironmentVariable(self, index, value)
        return previous
    }

    export override fn remove(self: mut _, borrow key: OsString) -> OsString? {
        previous = getEnvironmentVariable(self, key)
        removeEnvironmentVariable(self, key)
        return previous
    }

    export override fn contains(self, borrow key: OsString) -> Bool {
        return not isNull(getEnvironmentVariable(self, key))
    }

    export override fn asRange(capture self) -> own SizedRange<read MapEntry<OsString, OsString>> {
        return ProcessEnvironmentRange(snapshotEnvironment(self))
    }

    export override get fn size(self) -> UWord = snapshotEnvironment(self).size / 2
}

// A stable snapshot. The platform module supplies alternating keys and values; entries are created only when read.
private class ProcessEnvironmentRange : SizedRange<read MapEntry<OsString, OsString>> {
    private entries: mut Array<OsString> = init
    private var nextIndex: UWord = 0

    export override get fn size(self) -> UWord = (self.entries.size - self.nextIndex) / 2

    export override get fn front(self) -> read MapEntry<OsString, OsString> {
        if self.nextIndex >= self.entries.size {
            throw EmptyRangeException()
        }
        return MapEntry(self.entries[self.nextIndex], self.entries[self.nextIndex + 1])
    }

    export override fn popFront(self: mut _) {
        if self.nextIndex < self.entries.size {
            set self.nextIndex = self.nextIndex + 2
        }
    }
}

// A libc environment operation failed. This is an IOException, not an Error, so callers can catch it.
export class EnvironmentException : IOException {
    export operation: String = init
    export errno: S32 = init

    export constructor {
        mixin ThrowableTrait(self.operation + " failed with errno " + self.errno.toString())
    }
}
