package emerge.core.utf8

import emerge.std.collections.ArrayList

// appends the UTF-8 encoding of [codepoint] to [target]
// @throws InvalidCodepointException if [codepoint] is a UTF-16 surrogate or beyond the unicode range
export fn encodeCodepoint(codepoint: U32, borrow target: mut ArrayList<S8>) {
    if codepoint < 0x80 {
        target.append(codepoint.asU8().asS8())
        return
    }

    if codepoint < 0x800 {
        target.append((codepoint.logicalBitShiftRight(6) | 0b11000000).asU8().asS8())
        target.append(continuationByte(codepoint, 0))
        return
    }

    if codepoint >= 0xD800 and codepoint <= 0xDFFF {
        throw InvalidCodepointException("Codepoint " + codepoint.toString() + " is a UTF-16 surrogate")
    }

    if codepoint < 0x10000 {
        target.append((codepoint.logicalBitShiftRight(12) | 0b11100000).asU8().asS8())
        target.append(continuationByte(codepoint, 6))
        target.append(continuationByte(codepoint, 0))
        return
    }

    if codepoint > 0x10FFFF {
        throw InvalidCodepointException("Codepoint " + codepoint.toString() + " is beyond the unicode range")
    }

    target.append((codepoint.logicalBitShiftRight(18) | 0b11110000).asU8().asS8())
    target.append(continuationByte(codepoint, 12))
    target.append(continuationByte(codepoint, 6))
    target.append(continuationByte(codepoint, 0))
}

// @return the continuation byte (10xxxxxx) with the 6 bits of [codepoint] that start at [shift]
private nothrow fn continuationByte(codepoint: U32, shift: U8) -> S8 = ((codepoint.logicalBitShiftRight(shift) & 0b00111111) | 0b10000000).asU8().asS8()

// a number that is no unicode scalar value, and so cannot be part of a String
export class InvalidCodepointException : Throwable {
    private _message: String = init
    nothrow constructor {
        mixin ThrowableTrait(self._message)
    }
}
