package emerge.core

import emerge.core.hash.{Hashable, HashState}

// A string as the target OS stores it: raw bytes on Linux. Unlike String, an OsString need not be valid UTF-8.
// It cannot contain NUL, which the supported C interfaces use as the terminator.
export class OsString : const NonToken & Equatable<OsString> & Hashable {
    // the bytes as the target OS stores them, without a terminating NUL
    export bytes: const Array<S8> = init

    private nothrow constructor {}

    export fn of(value: String) -> own OsString = OsString.ofBytes(value.utf8Data)

    // @throws ContractViolationError if [bytes] contains NUL
    export fn ofBytes(capture bytes: const Array<S8>) -> own OsString {
        foreach byte in bytes {
            if byte == 0 {
                throw ContractViolationError("an OS string cannot contain NUL")
            }
        }
        return OsString(bytes)
    }

    // @return the UTF-8 String with the same bytes
    // @throws InvalidUtf8Exception if the bytes are not valid UTF-8; callers can catch this and still use [bytes]
    export fn toString(self) -> String = String.fromUtf8(self.bytes)

    export override operator fn equals(self, borrow other: read OsString) -> Bool {
        if self.bytes.size != other.bytes.size {
            return false
        }
        foreach index in 0..<self.bytes.size {
            if self.bytes[index] != other.bytes[index] {
                return false
            }
        }
        return true
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        foreach byte in self.bytes {
            state.addRaw(byte.toU8Lossy().toUWord())
        }
        state.addRaw(self.bytes.size)
    }
}
