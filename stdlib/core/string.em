package emerge.core

import emerge.core.safemath.{plusModulo, minusModulo}
import emerge.platform.panic
import emerge.core.utf8.{countCodepoints, getNextCodepointAt, encodeCodepoint}
import emerge.core.unicode.isWhitespace
import emerge.core.hash.{Hashable, HashState}
import emerge.std.collections.{ArrayList, copyToArrayOfConst}
import emerge.std.io.InMemoryPrintStream
import emerge.core.range.{UWordRange, Iterable, FiniteRange, EmptyRangeException}

// Text: a sequence of unicode codepoints. All functions of String work on codepoints: [size] counts codepoints, an index
// is the position of a codepoint, and substrings start and end at codepoint boundaries.
//
// String knows neither graphemes (what a reader perceives as one character) nor normalization. "e" followed by the
// combining circumflex U+0302 renders as "ê", but it is two codepoints: its size is 2, it starts with "e", and it
// doesn't equal the precomposed "ê" (U+00EA). Callers that care about these cases have to handle them.
//
// String is for text only. To handle bytes, read [utf8Data] or keep an Array<S8>.
export class String : NonToken & Hashable & Equatable<String> & Iterable<U32> & Autocopy {
    // the UTF-8 encoding of this string; always valid UTF-8
    export utf8Data: const Array<S8> = init

    // the number of codepoints in this string
    export size: UWord = init

    private nothrow constructor {}

    export override nothrow intrinsic fn copy(self) -> String

    // @return a String of the given bytes
    // @throws InvalidUtf8Exception if the bytes are not valid UTF-8
    export fn fromUtf8(capture utf8Data: const Array<S8>) -> own String {
        size = countCodepoints(utf8Data)
        return String(utf8Data, size)
    }

    // @return a String of only [codepoint]
    // @throws InvalidCodepointException if [codepoint] is a UTF-16 surrogate or beyond the unicode range
    export fn fromCodepoint(codepoint: U32) -> own String {
        utf8Data: mut _ = ArrayList::<S8>()
        encodeCodepoint(codepoint, utf8Data)
        return String(utf8Data.copyToArrayOfConst(), 1)
    }

    // @return a String of the given codepoints
    // @throws InvalidCodepointException if one of [codepoints] is a UTF-16 surrogate or beyond the unicode range
    export fn fromCodepoints(codepoints: Iterable<U32>) -> own String {
        utf8Data: mut _ = ArrayList::<S8>()
        var size: UWord = 0
        foreach codepoint in codepoints {
            encodeCodepoint(codepoint, utf8Data)
            set size += 1
        }
        return String(utf8Data.copyToArrayOfConst(), size)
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

    // Takes constant time if this string is only ASCII, otherwise time proportional to [index]: to look at all
    // codepoints, iterate the string instead.
    // @return the codepoint at [index]
    // @throws ArrayIndexOutOfBoundsError if [index] is not less than [size]
    export operator fn getAtIndex(self, index: UWord) -> U32 {
        if index >= self.size {
            throw ArrayIndexOutOfBoundsError(index)
        }

        return getNextCodepointAt(self.utf8Data, self.byteOffsetOf(index, 0, 0)).first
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

    // @return an independent copy of this string's data, with the same stored codepoint count
    export nothrow fn trimmed(self) -> own String = String(self.utf8Data.trimmed(), self.size)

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
        byteOffset = self.byteOffsetOfNext(needle, 0) ?: return null
        return self.countCodepointsBetween(0, byteOffset)
    }

    // `needle in string`
    export nothrow operator fn contains(self, borrow needle: read String) -> Bool {
        self.indexOf(needle) ?: return false
        return true
    }

    // @return this string without the whitespace at its start and end, see [isWhitespace]. Shares the data of this string.
    export fn trim(self) -> own String = self.trimStart().trimEnd()

    // @return this string without the whitespace at its start, see [isWhitespace]. Shares the data of this string.
    export fn trimStart(self) -> own String {
        var startByteOffset: UWord = 0
        var nCodepoints = self.size
        while startByteOffset < self.utf8Data.size {
            if not isWhitespace(getNextCodepointAt(self.utf8Data, startByteOffset).first) {
                break
            }
            set startByteOffset += nBytesOfCodepointStartingWith(self.utf8Data[startByteOffset])
            set nCodepoints -= 1
        }

        return String(self.utf8Data[startByteOffset..<$], nCodepoints)
    }

    // @return this string without the whitespace at its end, see [isWhitespace]. Shares the data of this string.
    export fn trimEnd(self) -> own String {
        var endByteOffset = self.utf8Data.size
        var nCodepoints = self.size
        while endByteOffset > 0 {
            var lastCodepointOffset = endByteOffset - 1
            while not startsCodepoint(self.utf8Data[lastCodepointOffset]) {
                set lastCodepointOffset -= 1
            }
            if not isWhitespace(getNextCodepointAt(self.utf8Data, lastCodepointOffset).first) {
                break
            }
            set endByteOffset = lastCodepointOffset
            set nCodepoints -= 1
        }

        return String(self.utf8Data[0..<endByteOffset], nCodepoints)
    }

    // The parts of this string between the occurrences of [delimiter], found one after the other while iterating. There
    // is one more of them than there are delimiters, so they can be empty: "a,,b" has "a", "" and "b", and an empty
    // string has one empty part. The parts share the data of this string.
    // @throws ContractViolationError if [delimiter] is empty
    export fn splittingAt(capture self, delimiter: String) -> own StringSplitRange {
        if delimiter.size == 0 {
            throw ContractViolationError("the delimiter must not be empty")
        }

        range: own _ = StringSplitRange(self, delimiter, null, 0)
        range.popFront()
        return range
    }

    // The lines of this string without their ends ("\n" or "\r\n"), found one after the other while iterating. A line
    // end at the end of the string ends the last line and doesn't start another one, so an empty string has no lines.
    // The lines share the data of this string.
    export fn lines(capture self) -> own StringLinesRange {
        range: own _ = StringLinesRange(self, null, 0)
        range.popFront()
        return range
    }

    // @return this string with [new] in place of every occurrence of [old]. Occurrences are searched from the start and
    // don't overlap: "aaa" has one of "aa".
    // @throws ContractViolationError if [old] is empty
    export fn replace(capture self, old: String, new: String) -> own String = self.splittingAt(old).join(new)

    // the codepoints of this string
    export override fn asRange(self) -> own StringCodepointsRange = StringCodepointsRange(self.utf8Data)

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        var nCodepoints = 0 as UWord
        foreach codepoint in self {
            state.addRaw(codepoint.toUWord())
            set nCodepoints += 1
        }
        state.addRaw(nCodepoints)
    }

    // @return the offset in [utf8Data] of the first occurrence of [needle] that starts at or after [startByteOffset], or
    // null if there is none
    private nothrow fn byteOffsetOfNext(self, borrow needle: read String, startByteOffset: UWord) -> UWord? {
        if needle.utf8Data.size > self.utf8Data.size {
            return null
        }

        // needle is valid UTF-8, so its bytes can only match where a codepoint starts
        lastPossibleByteOffset = self.utf8Data.size.minusModulo(needle.utf8Data.size)
        var byteOffset = startByteOffset
        while byteOffset <= lastPossibleByteOffset {
            if self.hasBytesAt(byteOffset, needle) {
                return byteOffset
            }
            set byteOffset = byteOffset.plusModulo(1 as UWord)
        }

        return null
    }

    // @return how many codepoints start in [utf8Data] from [startByteOffset] up to, but excluding, [endByteOffset]
    private nothrow fn countCodepointsBetween(self, startByteOffset: UWord, endByteOffset: UWord) -> UWord {
        if self.size == self.utf8Data.size {
            // only ASCII, one byte per codepoint
            return endByteOffset.minusModulo(startByteOffset)
        }

        var nCodepoints: UWord = 0
        var byteOffset = startByteOffset
        while byteOffset < endByteOffset {
            if startsCodepoint(self.utf8Data.getOrPanic(byteOffset)) {
                set nCodepoints = nCodepoints.plusModulo(1 as UWord)
            }
            set byteOffset = byteOffset.plusModulo(1 as UWord)
        }
        return nCodepoints
    }

    // @param startByteOffset where a codepoint starts, or the size of [utf8Data]
    // @param endByteOffset like [startByteOffset], and not less than it
    // @return the codepoints between the offsets. Shares the data of this string.
    private fn substringOfBytes(self, startByteOffset: UWord, endByteOffset: UWord) -> own String {
        return String(self.utf8Data[startByteOffset..<endByteOffset], self.countCodepointsBetween(startByteOffset, endByteOffset))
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
            set byteOffset += nBytesOfCodepointStartingWith(self.utf8Data[byteOffset])
            set currentCodepointIndex += 1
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

        set self.byteOffset += nBytesOfCodepointStartingWith(self.utf8Data[self.byteOffset])
        if self.byteOffset < self.utf8Data.size {
            set self.cachedFront = getNextCodepointAt(self.utf8Data, self.byteOffset).first
            set self.frontCached = true
        } else {
            set self.frontCached = false
        }
    }
}

// see [String.splittingAt]
export class StringSplitRange : FiniteRange<String> & Iterable<String> & Copyable {
    private text: String = init
    private delimiter: String = init
    // null if there are no more parts
    private var part: String? = init
    // the offset in the bytes of [text] where the part after [part] starts; null if [part] is the last one
    private var nextPartByteOffset: UWord? = init

    private nothrow constructor {}

    export override get fn front(self) -> String = self.part ?: throw EmptyRangeException()

    export override fn popFront(self: mut _) {
        startByteOffset = self.nextPartByteOffset
        if isNull(startByteOffset) {
            set self.part = null
            return
        }

        endByteOffset = self.text.byteOffsetOfNext(self.delimiter, startByteOffset)
        if isNull(endByteOffset) {
            set self.part = self.text.substringOfBytes(startByteOffset, self.text.utf8Data.size)
            set self.nextPartByteOffset = null
        } else {
            set self.part = self.text.substringOfBytes(startByteOffset, endByteOffset)
            set self.nextPartByteOffset = endByteOffset + self.delimiter.utf8Data.size
        }
    }

    export override fn copy(self) -> own StringSplitRange = StringSplitRange(self.text, self.delimiter, self.part, self.nextPartByteOffset)
    export override fn asRange(self) -> own StringSplitRange = self.copy()
}

// see [String.lines]
export class StringLinesRange : FiniteRange<String> & Iterable<String> & Copyable {
    private text: String = init
    // null if there are no more lines
    private var line: String? = init
    // the offset in the bytes of [text] where the line after [line] starts; their size if [line] is the last one
    private var nextLineByteOffset: UWord = init

    private nothrow constructor {}

    export override get fn front(self) -> String = self.line ?: throw EmptyRangeException()

    export override fn popFront(self: mut _) {
        startByteOffset = self.nextLineByteOffset
        if startByteOffset >= self.text.utf8Data.size {
            set self.line = null
            return
        }

        lineFeedByteOffset = self.text.byteOffsetOfNext("\n", startByteOffset)
        if isNull(lineFeedByteOffset) {
            set self.line = self.text.substringOfBytes(startByteOffset, self.text.utf8Data.size)
            set self.nextLineByteOffset = self.text.utf8Data.size
            return
        }

        var endByteOffset: UWord = lineFeedByteOffset
        if endByteOffset > startByteOffset and self.text.utf8Data[endByteOffset - 1] == CARRIAGE_RETURN {
            set endByteOffset -= 1
        }
        set self.line = self.text.substringOfBytes(startByteOffset, endByteOffset)
        set self.nextLineByteOffset = lineFeedByteOffset + 1
    }

    export override fn copy(self) -> own StringLinesRange = StringLinesRange(self.text, self.line, self.nextLineByteOffset)
    export override fn asRange(self) -> own StringLinesRange = self.copy()
}

private CARRIAGE_RETURN: S8 = 13

// @return the elements of [self] one after the other, with [separator] between each two of them
export fn join(capture self: Iterable<String>, separator: String) -> own String {
    joined: mut _ = InMemoryPrintStream.new()
    var isFirst = true
    foreach part in self {
        if not isFirst {
            joined.put(separator)
        }
        set isFirst = false
        joined.put(part)
    }
    return String.fromUtf8(joined.copyToByteArray())
}

// @param byte a byte of valid UTF-8
// @return whether a codepoint starts with [byte], i.e. it is not a continuation byte (10xxxxxx)
nothrow fn startsCodepoint(byte: S8) -> Bool = byte >= -64

// @param leadByte the first byte of a codepoint in valid UTF-8
// @return the number of bytes that codepoint takes
nothrow fn nBytesOfCodepointStartingWith(leadByte: S8) -> UWord {
    // 0xxxxxxx is 0 or more; 11110xxx is -16 or more; 1110xxxx is -32 or more; 110xxxxx is -64 or more
    return if (leadByte >= 0) 1 else if (leadByte >= -16) 4 else if (leadByte >= -32) 3 else 2
}
