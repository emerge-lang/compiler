package emerge.ffi.c

// A string as C takes it: bytes that end with NUL and contain no other. C reads up to the first NUL, so a NUL inside
// would cut the string short without anybody noticing; this class rules that out when it is constructed.
export class CString : const NonToken {
    // the bytes and the terminating NUL
    private bytesWithNul: const Array<S8> = init

    private nothrow constructor {}

    // a copy of [bytes], with a NUL appended
    // @throws EmbeddedNulException if [bytes] contains NUL
    export fn of(borrow bytes: read Array<S8>) -> own CString {
        withNul: own _ = Array.new::<S8>(bytes.size + 1, 0 as S8)
        var index: UWord = 0
        while index < bytes.size {
            byte = bytes.getOrPanic(index)
            if byte == 0 {
                throw EmbeddedNulException(index)
            }
            set withNul[index] = byte
            set index = index + 1
        }
        return CString(withNul)
    }

    // the UTF-8 encoding of [str], with a NUL appended
    // @throws EmbeddedNulException if [str] contains NUL
    export fn of(str: String) -> own CString = CString.of(str.utf8Data)

    // The address of the first byte, to pass to C. It is valid as long as this object is referenced: hold it in a
    // variable while C uses the address, and C must not keep it beyond that.
    export get nothrow fn pointer(self) -> COpaquePointer = self.bytesWithNul.addressOfFirst()
}

export class EmbeddedNulException : Throwable {
    // where the NUL is in the bytes given to [CString.of]
    export index: UWord = init

    export constructor {
        mixin ThrowableTrait("a C string cannot contain NUL; found one at index " + self.index.toString())
    }
}
