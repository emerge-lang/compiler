package emerge.core

import emerge.core.safemath.{plusModulo, minusModulo}
import emerge.platform.panic
import emerge.core.utf8.{countCodepoints, getNextCodepointAt}
import emerge.core.hash.{Hashable, HashState}
import emerge.core.range.{UWordRange, Iterable, FiniteRange, EmptyRangeException}

// Text: a sequence of unicode codepoints. All functions of String work on codepoints: [size] counts codepoints, an index
// is the position of a codepoint, and substrings start and end at codepoint boundaries.
//
// String knows neither graphemes (what a reader perceives as one character) nor normalization. "e" followed by the
// combining circumflex U+0302 renders as "ê", but it is two codepoints: its size is 2, it starts with "e", and it
// doesn't equal the precomposed "ê" (U+00EA). Callers that care about these cases have to handle them.
//
// String is for text only. To handle bytes, read [utf8Data] or keep an Array<S8>.
export class String : const NonToken & Hashable & Equatable<String> & Iterable<U32> {
    // the UTF-8 encoding of this string; always valid UTF-8
    export utf8Data: const Array<S8> = init

    // the number of codepoints in this string
    export size: UWord = init

    private nothrow constructor {}

    // @return a String of the given bytes
    // @throws InvalidUtf8Exception if the bytes are not valid UTF-8
    export fn fromUtf8(capture utf8Data: const Array<S8>) -> own String {
        size = countCodepoints(utf8Data)
        return String(utf8Data, size)
    }

    export nothrow operator fn plus(self, borrow other: read String) -> own String {
        newSize = self.utf8Data.size.plusModulo(other.utf8Data.size)
        if newSize < self.utf8Data.size {
            panic("the concatenated string is too large")
        }

        newData: own Array<S8> = Array.new(newSize, 0 as S8)
        Array.copy(self.utf8Data, 0, newData, 0, self.utf8Data.size)
        Array.copy(other.utf8Data, 0, newData, self.utf8Data.size, other.utf8Data.size)

        // one valid UTF-8 sequence after another is valid UTF-8. There are no more codepoints than bytes, so this
        // can't overflow when the bytes didn't
        return String(newData, self.size.plusModulo(other.size))
    }

    export operator fn plus(self, borrow other: Printable) -> own String {
        return self.plus(other.printToString())
    }

    export override nothrow operator fn equals(self, borrow other: read String) -> Bool {
        // TODO: horribly inefficient. Needs Array::equals.
        if self.utf8Data.size != other.utf8Data.size {
            return false
        }

        return self.startsWith(other)
    }

    // @return the codepoints from [fromIndex] up to, but excluding, [toIndexExclusive]. Shares the data of this string.
    // @throws ArrayIndexOutOfBoundsError if [toIndexExclusive] is greater than [size], or [fromIndex] is greater than
    // [toIndexExclusive]
    export fn substring(self, fromIndex: UWord, toIndexExclusive: UWord) -> own String {
        if toIndexExclusive > self.size {
            throw ArrayIndexOutOfBoundsError(toIndexExclusive)
        }
        if fromIndex > toIndexExclusive {
            throw ArrayIndexOutOfBoundsError(fromIndex)
        }

        fromByteOffset = self.byteOffsetOf(fromIndex, 0, 0)
        toByteOffset = self.byteOffsetOf(toIndexExclusive, fromIndex, fromByteOffset)

        // both offsets are at codepoint boundaries, so the bytes between them are valid UTF-8
        return String(self.utf8Data[fromByteOffset..<toByteOffset], toIndexExclusive - fromIndex)
    }

    // `string[a..<b]`, same as [substring]
    export operator fn slice(self, fromIndex: UWord, toIndexExclusive: UWord) -> own String = self.substring(fromIndex, toIndexExclusive)

    // `string[range]` with a range value, same as [substring]
    export operator fn getAtIndex(self, borrow range: read UWordRange) -> own String = self.substring(range.start, range.endInclusive + 1)

    export nothrow fn startsWith(self, borrow prefix: read String) -> Bool = self.hasBytesAt(0, prefix)

    export nothrow fn endsWith(self, borrow suffix: read String) -> Bool {
        if suffix.utf8Data.size > self.utf8Data.size {
            return false
        }

        return self.hasBytesAt(self.utf8Data.size.minusModulo(suffix.utf8Data.size), suffix)
    }

    // @return the index of the first codepoint of the first occurrence of [needle] in this string, or null if it
    // doesn't occur. An empty [needle] occurs at index 0.
    export nothrow fn indexOf(self, borrow needle: read String) -> UWord? {
        if needle.utf8Data.size == 0 {
            return 0
        }
        if needle.utf8Data.size > self.utf8Data.size {
            return null
        }

        // needle is valid UTF-8, so its bytes can only match where a codepoint starts. Only checking there is
        // still necessary to count the codepoints.
        lastPossibleByteOffset = self.utf8Data.size.minusModulo(needle.utf8Data.size)
        var byteOffset: UWord = 0
        var codepointIndex: UWord = 0
        while byteOffset <= lastPossibleByteOffset {
            if startsCodepoint(self.utf8Data.getOrPanic(byteOffset)) {
                if self.hasBytesAt(byteOffset, needle) {
                    return codepointIndex
                }
                set codepointIndex = codepointIndex.plusModulo(1 as UWord)
            }
            set byteOffset = byteOffset.plusModulo(1 as UWord)
        }

        return null
    }

    // `needle in string`
    export nothrow operator fn contains(self, borrow needle: read String) -> Bool {
        self.indexOf(needle) ?: return false
        return true
    }

    // the codepoints of this string
    export override fn asRange(self) -> own StringCodepointsRange = StringCodepointsRange(self.utf8Data)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        var nCodepoints = 0 as UWord
        foreach codepoint in self {
            state.addRaw(codepoint.toUWord())
            set nCodepoints = nCodepoints + 1
        }
        state.addRaw(nCodepoints)
    }

    // @return whether the bytes of [part] are in [utf8Data], starting at [byteOffset]
    private nothrow fn hasBytesAt(self, byteOffset: UWord, borrow part: read String) -> Bool {
        endByteOffset = byteOffset.plusModulo(part.utf8Data.size)
        if endByteOffset < byteOffset or endByteOffset > self.utf8Data.size {
            return false
        }

        var index: UWord = 0
        while index < part.utf8Data.size {
            if self.utf8Data.getOrPanic(byteOffset.plusModulo(index)) != part.utf8Data.getOrPanic(index) {
                return false
            }
            set index = index.plusModulo(1 as UWord)
        }

        return true
    }

    // @param codepointIndex must not be greater than [size]
    // @param startCodepointIndex where to start searching; must not be greater than [codepointIndex]
    // @param startByteOffset the offset in [utf8Data] at which the codepoint at [startCodepointIndex] starts
    // @return the offset in [utf8Data] at which the codepoint at [codepointIndex] starts; the size of [utf8Data]
    // if [codepointIndex] equals [size]
    private fn byteOffsetOf(self, codepointIndex: UWord, startCodepointIndex: UWord, startByteOffset: UWord) -> UWord {
        if self.size == self.utf8Data.size {
            // only ASCII, one byte per codepoint
            return codepointIndex
        }

        var byteOffset = startByteOffset
        var currentCodepointIndex = startCodepointIndex
        while currentCodepointIndex < codepointIndex {
            set byteOffset = byteOffset + nBytesOfCodepointStartingWith(self.utf8Data[byteOffset])
            set currentCodepointIndex = currentCodepointIndex + 1
        }

        return byteOffset
    }
}

// the codepoints of a String, from the first to the last
export class StringCodepointsRange : FiniteRange<U32> {
    private utf8Data: const Array<S8> = init
    // where the current codepoint starts; the size of [utf8Data] if there are no more codepoints
    private var byteOffset: UWord = 0
    private var cachedFront: U32 = 0
    private var frontCached: Bool = false

    export override get fn front(self) -> U32 {
        if self.byteOffset >= self.utf8Data.size {
            throw EmptyRangeException()
        }

        if self.frontCached {
            return self.cachedFront
        }

        return getNextCodepointAt(self.utf8Data, self.byteOffset).first
    }

    export override fn popFront(self: mut _) {
        if self.byteOffset >= self.utf8Data.size {
            return
        }

        set self.byteOffset = self.byteOffset + nBytesOfCodepointStartingWith(self.utf8Data[self.byteOffset])
        if self.byteOffset < self.utf8Data.size {
            set self.cachedFront = getNextCodepointAt(self.utf8Data, self.byteOffset).first
            set self.frontCached = true
        } else {
            set self.frontCached = false
        }
    }
}

// @param byte a byte of valid UTF-8
// @return whether a codepoint starts with [byte], i.e. it is not a continuation byte (10xxxxxx)
nothrow fn startsCodepoint(byte: S8) -> Bool = byte >= -64

// @param leadByte the first byte of a codepoint in valid UTF-8
// @return the number of bytes that codepoint takes
nothrow fn nBytesOfCodepointStartingWith(leadByte: S8) -> UWord {
    // 0xxxxxxx is 0 or more; 11110xxx is -16 or more; 1110xxxx is -32 or more; 110xxxxx is -64 or more
    return if leadByte >= 0 1 else if leadByte >= -16 4 else if leadByte >= -32 3 else 2
}
