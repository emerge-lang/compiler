package emerge.platform

import emerge.ffi.c.{addressOfFirst, COpaquePointer, CString, cPointerAt}
import emerge.linux.libc.{currentEnvironment, getErrno, getenv, memcpy, setenv, strlen, unsetenv}
import emerge.std.collections.{ArrayList, copyToArrayOfConst}
import emerge.std.process.{EnvironmentException, ProcessEnvironment}

// Copies a NUL-terminated C string into an owned OsString. The caller must keep the source alive during the call.
fn copyOsString(cString: COpaquePointer) -> own OsString {
    length = strlen(cString)
    bytes: own _ = Array.new::<S8>(length, 0 as S8)
    if length > 0 {
        memcpy(bytes.addressOfFirst(), cString, length)
    }
    return OsString.ofBytes(bytes)
}

// Copies the process arguments into Emerge values. The LLVM entry-point wrapper calls this only when main declares
// an argv parameter. The World parameter keeps process-state access behind the same authority boundary as other
// platform module operations; the raw pointers themselves are supplied by the C entry point, not by Emerge code.
export fn copyArgv(borrow world: read World, argc: S32, argv: COpaquePointer) -> own Array<OsString> {
    arguments: mut _ = ArrayList::<OsString>()
    foreach index in 0..<argc.toUWordLossy() {
        arguments.append(copyOsString(cPointerAt(argv, index)))
    }
    return arguments.copyToArrayOfConst()
}

export fn getEnvironmentVariable(borrow environment: read ProcessEnvironment, borrow name: read OsString) -> own OsString? {
    cName = CString.of(name.bytes)
    cValue = getenv(cName.pointer)
    if isNull(cValue) {
        return null
    }
    // getenv's pointer can be invalidated by the next environment call, so copy it before doing anything else.
    return copyOsString(cValue!!)
}

export fn setEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString, borrow value: read OsString) {
    cName = CString.of(name.bytes)
    cValue = CString.of(value.bytes)
    // setenv copies both strings, so the CStrings can be released when this call returns.
    if setenv(cName.pointer, cValue.pointer, 1) != 0 {
        throw EnvironmentException("setenv", getErrno())
    }
}

export fn removeEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString) {
    cName = CString.of(name.bytes)
    if unsetenv(cName.pointer) != 0 {
        throw EnvironmentException("unsetenv", getErrno())
    }
}

// Returns alternating names and values. Malformed entries are skipped and the first occurrence of a name wins,
// matching getenv lookup. Everything is copied: later libc calls cannot invalidate this snapshot.
export fn snapshotEnvironment(borrow environment: read ProcessEnvironment) -> own Array<OsString> {
    entries: mut _ = ArrayList::<OsString>()
    pointers = currentEnvironment()
    if isNull(pointers) {
        return Array.empty::<OsString>()
    }
    environmentPointers = pointers!!

    var index: UWord = 0
    while true {
        cEntry = cPointerAt(environmentPointers, index)
        if isNull(cEntry) {
            break
        }
        entry = copyOsString(cEntry!!)
        separator = indexOfEquals(entry.bytes)
        if not isNull(separator) {
            separatorIndex = separator!!
            if separatorIndex > 0 {
                name = OsString.ofBytes(entry.bytes[0..<separatorIndex])
                value = OsString.ofBytes(entry.bytes[separatorIndex + 1..<entry.bytes.size])
                if not containsName(entries, name) {
                    entries.append(name)
                    entries.append(value)
                }
            }
        }
        set index = index + 1
    }
    return entries.copyToArrayOfConst()
}

private fn indexOfEquals(bytes: read Array<S8>) -> UWord? {
    foreach index in 0..<bytes.size {
        if bytes[index] == 61 {
            return index
        }
    }
    return null
}

private fn containsName(entries: read ArrayList<OsString>, name: read OsString) -> Bool {
    var index: UWord = 0
    while index < entries.size {
        if entries[index].equals(name) {
            return true
        }
        set index = index + 2
    }
    return false
}
