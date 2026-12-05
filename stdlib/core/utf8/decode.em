package emerge.core.utf8

import emerge.std.collections.ArrayList
import emerge.core.range.{Iterable, FiniteRange, EmptyRangeException}

// decodes the codepoint in [data] at [index].
// @return first: the codepoint, second: the index of the next codepoint, or null if the end of data has been reached
// @throws InvalidUtf8Exception
export fn getNextCodepointAt(borrow data: Array<S8>, index: UWord) -> Pair<out U32, out UWord?> {
    byte1 = data[index]
    if byte1 >= 0 {
        nextIndex = index + 1
        hasNext = data.size > nextIndex
        return Pair(byte1.asU8().toU32(), if hasNext nextIndex else null)
    }
    
    // 11000000 = -64
    // 11011111 = -33
    // 11100000 = -32
    // 11101111 = -17
    // 11110000 = -16
    // 11110111 = -9
    nBytesInCodepoint: UWord = if byte1 >= -8 {
        throw InvalidUtf8Exception("Invalid bit pattern in first byte of codepoint at index " + index.toString())
    } else if byte1 >= -16 {
        4
    } else if byte1 >= -32 {
        3
    } else if byte1 >= -64 {
        2
    } else {
        throw InvalidUtf8Exception("Invalid bit pattern in first byte of codepoint at index " + index.toString())
    }
    
    if data.size < index + nBytesInCodepoint {
        throw InvalidUtf8Exception("Data ends in the middle of a " + nBytesInCodepoint.toString() + "-byte codepoint; the faulty codepoint starts at index " + index.toString())
    }
    indexOfNextCodepoint = if data.size > index + nBytesInCodepoint {
        index + nBytesInCodepoint
    } else {
        null
    }
    
    leadBitsMask: S8 = if nBytesInCodepoint == 2 0b00011111 else if nBytesInCodepoint == 3 0b00001111 else 0b00000111
    var codepoint = (byte1 & leadBitsMask).asU8().toU32()
    var offset: UWord = 1
    while offset < nBytesInCodepoint {
        set codepoint = codepoint.bitShiftLeft(6) | getContinuationBits(data, index, offset)
        set offset = offset + 1
    }

    // UTF-8 must encode each codepoint in the shortest possible form, so that the encoding is unambiguous
    minCodepoint: U32 = if nBytesInCodepoint == 2 0x80 else if nBytesInCodepoint == 3 0x800 else 0x10000
    if codepoint < minCodepoint {
        throw InvalidUtf8Exception("Overlong encoding of codepoint " + codepoint.toString() + " at index " + index.toString())
    }
    if codepoint >= 0xD800 and codepoint <= 0xDFFF {
        throw InvalidUtf8Exception("Encoded UTF-16 surrogate " + codepoint.toString() + " at index " + index.toString())
    }
    if codepoint > 0x10FFFF {
        throw InvalidUtf8Exception("Codepoint " + codepoint.toString() + " at index " + index.toString() + " is beyond the unicode range")
    }

    return Pair(codepoint, indexOfNextCodepoint)
}

// @return the 6 payload bits of the continuation byte at [codepointIndex] + [offset]
// @throws InvalidUtf8Exception if that byte is not a continuation byte (10xxxxxx)
fn getContinuationBits(borrow data: Array<S8>, codepointIndex: UWord, offset: UWord) -> U32 {
    byte = data[codepointIndex + offset]
    // 10000000 = -128
    // 10111111 = -65
    if byte >= -64 {
        throw InvalidUtf8Exception("Invalid bit pattern in byte " + (offset + 1).toString() + " of the codepoint at index " + codepointIndex.toString())
    }
    return (byte & 0b00111111).asU8().toU32()
}

// @return the number of codepoints in [bytes]
// @throws InvalidUtf8Exception if [bytes] is not valid UTF-8
export fn countCodepoints(borrow bytes: Array<S8>) -> UWord {
    var nCodepoints: UWord = 0
    var index = 0 as UWord
    while index < bytes.size {
        codepointAndNextIndex = getNextCodepointAt(bytes, index)
        set nCodepoints = nCodepoints + 1
        set index = codepointAndNextIndex.second ?: break
    }
    return nCodepoints
}

export class InvalidUtf8Exception : Throwable {
    private _message: String = init
    nothrow constructor {
        mixin ThrowableTrait(self._message)
    }
}

export class StringCodepoints : Iterable<U32> {
    private utf8Data: const Array<S8> = init

    export override fn asRange(self) -> own StringCodepointsRange = StringCodepointsRange(self.utf8Data)
}

export fn codepoints(self: String) = StringCodepoints(self.utf8Data)

export class StringCodepointsRange : FiniteRange<U32> {
    private utf8Data: const Array<S8> = init
    private var cachedFront: U32 = 0
    private var frontCached: Bool = false
    private var atIndex: UWord = 0

    export override get fn front(self) -> U32 {
        if self.atIndex >= self.utf8Data.size {
            throw EmptyRangeException()
        }

        if self.frontCached {
            return self.cachedFront
        }

        return getNextCodepointAt(self.utf8Data, self.atIndex).first
    }

    export override fn popFront(self: mut _) {
        set self.atIndex = getNextCodepointAt(self.utf8Data, self.atIndex).second ?: self.utf8Data.size
        if self.atIndex < self.utf8Data.size {
            set self.cachedFront = getNextCodepointAt(self.utf8Data, self.atIndex).first
            set self.frontCached = true
        } else {
            set self.frontCached = false
        }
    }
}