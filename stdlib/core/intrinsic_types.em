package emerge.core

import emerge.platform.panic
import emerge.std.io.PrintStream
import emerge.std.collections.ArrayList
import emerge.core.range.{ArrayRange, Iterable, S8Range, U8Range, S16Range, U16Range, S32Range, U32Range, S64Range, U64Range, SWordRange, UWordRange}
import emerge.core.hash.{Hashable, HashState}
import emerge.core.safemath.{plusModulo, minusModulo}

export atom Unit

export interface Any {}

// the supertype of everything that is no token. Every class that is not declared `token` is a subtype
// without saying so, an interface is one where it inherits from it.
export interface NonToken {}

export class Nothing : const Any {
    private nothrow constructor {
        panic("Cannot create instances of emerge.core.Nothing")
    }
}

export class F32 : const Any {
    private nothrow constructor {}

    export intrinsic nothrow fn toF64(self) -> F64

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic fn asS64(self) -> S64
    export intrinsic nothrow fn toS64Lossy(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
}

export class F64 : const Any {
    private nothrow constructor {}

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic fn asS64(self) -> S64
    export intrinsic nothrow fn toS64Lossy(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord

    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
}

// Conversions between the number types come in three names:
// * toX()    is lossless: the value is always preserved. It never fails.
// * asX()    is checked: it throws ArithmeticError unless the target type holds the exact value.
// * toXLossy() never fails, but may lose information: integers are fitted to the width of the
//   target type and read with its sign, floats are rounded to the nearest representable value.
// There is no identity conversion; copy() exists for that.

export class S8 : const Any & Printable & Hashable & Equatable<S8> & Comparable<S8> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn unaryMinus(self) -> S8
    export intrinsic nothrow operator fn bitwiseNot(self) -> S8

    export intrinsic operator fn plus(self, borrow summand: S8) -> S8
    export intrinsic operator fn minus(self, borrow operand: S8) -> S8
    export intrinsic operator fn times(self, borrow factor: S8) -> S8
    export intrinsic operator fn divideBy(self, borrow divisor: S8) -> S8
    export intrinsic nothrow fn rem(self, borrow divisor: S8) -> S8
    export fn pow(self, power: UWord) -> S8 {
        var result = 1 as S8
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> S8
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> S8
    export intrinsic nothrow fn arithmeticBitShiftRight(self, borrow amount: U8) -> S8
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: S8) -> S8
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: S8) -> S8
    export intrinsic nothrow operator fn `xor`(self, borrow other: S8) -> S8

    export override intrinsic nothrow operator fn compareTo(self, borrow other: S8) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: S8) -> Bool

    export nothrow fn abs(self) -> S8 = if (self < 0) -self else self.copy()

    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8

    export intrinsic nothrow fn toS16(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic nothrow fn toS32(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic nothrow fn toSWord(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
    export intrinsic nothrow fn toF32(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toS64().toString()
    export fn toString(self, base: UWord) -> String = self.toS64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toS64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toSWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: S8) -> own S8Range {
        if endExclusive == S8.min() {
            // effectively empty, this range also is
            return S8Range(0, -1)
        }

        return S8Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: S8) -> own S8Range = S8Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> S8

    export nothrow fn min() -> S8 = -128
    export nothrow fn max() -> S8 = 127

    export fn fromString(borrow string: String) -> S8 = S8.fromString(string, 10)
    export fn fromString(borrow string: String, base: UWord) -> S8 {
        requireValidBase(base)
        isNegative = string.startsWith("-")
        hasSign = isNegative or string.startsWith("+")
        // S8.min() has no positive counterpart: a negative number can have a magnitude one larger than S8.max()
        // 32-bit arithmetic is native on all targets, and no slower than 8-bit arithmetic
        maxPositive = S8.max().asU8().toU32()
        maxMagnitude = if (isNegative) maxPositive + 1 else maxPositive
        magnitude = parseDigitsU32(string, base, hasSign, maxMagnitude, "S8")
        if not isNegative {
            return magnitude.asU8().asS8()
        }
        if magnitude > maxPositive {
            return S8.min()
        }
        return -(magnitude.asU8().asS8())
    }
}

export class U8 : const Any & Printable & Hashable & Equatable<U8> & Comparable<U8> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> U8

    export intrinsic operator fn plus(self, borrow summand: U8) -> U8
    export intrinsic operator fn minus(self, borrow operand: U8) -> U8
    export intrinsic operator fn times(self, borrow factor: U8) -> U8
    export intrinsic operator fn divideBy(self, borrow divisor: U8) -> U8
    export intrinsic nothrow fn rem(self, borrow divisor: U8) -> U8
    export fn pow(self, power: UWord) -> U8 {
        var result = 1 as U8
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> U8
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> U8
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: U8) -> U8
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: U8) -> U8
    export intrinsic nothrow operator fn `xor`(self, borrow other: U8) -> U8

    export override intrinsic nothrow operator fn compareTo(self, borrow other: U8) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: U8) -> Bool

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8

    export intrinsic nothrow fn toS16(self) -> S16
    export intrinsic nothrow fn toU16(self) -> U16
    export intrinsic nothrow fn toS32(self) -> S32
    export intrinsic nothrow fn toU32(self) -> U32
    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic nothrow fn toU64(self) -> U64
    export intrinsic nothrow fn toSWord(self) -> SWord
    export intrinsic nothrow fn toUWord(self) -> UWord
    export intrinsic nothrow fn toF32(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toU64().toString()
    export fn toString(self, base: UWord) -> String = self.toU64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toU64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toUWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: U8) -> own U8Range {
        if endExclusive == U8.min() {
            // effectively empty, this range also is
            return U8Range(1, 0)
        }

        return U8Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: U8) -> own U8Range = U8Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> U8

    export nothrow fn min() -> U8 = 0
    export nothrow fn max() -> U8 = 255

    export fn fromString(borrow string: String) -> U8 = U8.fromString(string, 10)
    export fn fromString(borrow string: String, base: UWord) -> U8 {
        requireValidBase(base)
        // -0 is rejected, too: a minus sign never makes sense for an unsigned number
        if string.startsWith("-") {
            throw NumberFormatException(string + " is negative, U8 cannot represent it")
        }
        // 32-bit arithmetic is native on all targets, and no slower than 8-bit arithmetic
        return parseDigitsU32(string, base, string.startsWith("+"), U8.max().toU32(), "U8").asU8()
    }
}

export class S16 : const Any & Printable & Hashable & Equatable<S16> & Comparable<S16> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn unaryMinus(self) -> S16
    export intrinsic nothrow operator fn bitwiseNot(self) -> S16

    export intrinsic operator fn plus(self, borrow summand: S16) -> S16
    export intrinsic operator fn minus(self, borrow operand: S16) -> S16
    export intrinsic operator fn times(self, borrow factor: S16) -> S16
    export intrinsic operator fn divideBy(self, borrow divisor: S16) -> S16
    export intrinsic nothrow fn rem(self, borrow divisor: S16) -> S16
    export fn pow(self, power: UWord) -> S16 {
        var result = 1 as S16
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> S16
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> S16
    export intrinsic nothrow fn arithmeticBitShiftRight(self, borrow amount: U8) -> S16
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: S16) -> S16
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: S16) -> S16
    export intrinsic nothrow operator fn `xor`(self, borrow other: S16) -> S16

    export override intrinsic nothrow operator fn compareTo(self, borrow other: S16) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: S16) -> Bool

    export nothrow fn abs(self) -> S16 = if (self < 0) -self else self.copy()

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16

    export intrinsic nothrow fn toS32(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic nothrow fn toSWord(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
    export intrinsic nothrow fn toF32(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toS64().toString()
    export fn toString(self, base: UWord) -> String = self.toS64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toS64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toSWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: S16) -> own S16Range {
        if endExclusive == S16.min() {
            // effectively empty, this range also is
            return S16Range(0, -1)
        }

        return S16Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: S16) -> own S16Range = S16Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> S16

    export nothrow fn min() -> S16 = -32768
    export nothrow fn max() -> S16 = 32767

    export fn fromString(borrow string: String) -> S16 = S16.fromString(string, 10)
    export fn fromString(borrow string: String, base: UWord) -> S16 {
        requireValidBase(base)
        isNegative = string.startsWith("-")
        hasSign = isNegative or string.startsWith("+")
        // S16.min() has no positive counterpart: a negative number can have a magnitude one larger than S16.max()
        // 32-bit arithmetic is native on all targets, and no slower than 16-bit arithmetic
        maxPositive = S16.max().asU16().toU32()
        maxMagnitude = if (isNegative) maxPositive + 1 else maxPositive
        magnitude = parseDigitsU32(string, base, hasSign, maxMagnitude, "S16")
        if not isNegative {
            return magnitude.asU16().asS16()
        }
        if magnitude > maxPositive {
            return S16.min()
        }
        return -(magnitude.asU16().asS16())
    }
}

export class U16 : const Any & Printable & Hashable & Equatable<U16> & Comparable<U16> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> U16

    export intrinsic operator fn plus(self, borrow summand: U16) -> U16
    export intrinsic operator fn minus(self, borrow operand: U16) -> U16
    export intrinsic operator fn times(self, borrow factor: U16) -> U16
    export intrinsic operator fn divideBy(self, borrow divisor: U16) -> U16
    export intrinsic nothrow fn rem(self, borrow divisor: U16) -> U16
    export fn pow(self, power: UWord) -> U16 {
        var result = 1 as U16
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> U16
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> U16
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: U16) -> U16
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: U16) -> U16
    export intrinsic nothrow operator fn `xor`(self, borrow other: U16) -> U16

    export override intrinsic nothrow operator fn compareTo(self, borrow other: U16) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: U16) -> Bool

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16

    export intrinsic nothrow fn toS32(self) -> S32
    export intrinsic nothrow fn toU32(self) -> U32
    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic nothrow fn toU64(self) -> U64
    export intrinsic nothrow fn toSWord(self) -> SWord
    export intrinsic nothrow fn toUWord(self) -> UWord
    export intrinsic nothrow fn toF32(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toU64().toString()
    export fn toString(self, base: UWord) -> String = self.toU64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toU64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toUWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: U16) -> own U16Range {
        if endExclusive == U16.min() {
            // effectively empty, this range also is
            return U16Range(1, 0)
        }

        return U16Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: U16) -> own U16Range = U16Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> U16

    export nothrow fn min() -> U16 = 0
    export nothrow fn max() -> U16 = 65535

    export fn fromString(borrow string: String) -> U16 = U16.fromString(string, 10)
    export fn fromString(borrow string: String, base: UWord) -> U16 {
        requireValidBase(base)
        // -0 is rejected, too: a minus sign never makes sense for an unsigned number
        if string.startsWith("-") {
            throw NumberFormatException(string + " is negative, U16 cannot represent it")
        }
        // 32-bit arithmetic is native on all targets, and no slower than 16-bit arithmetic
        return parseDigitsU32(string, base, string.startsWith("+"), U16.max().toU32(), "U16").asU16()
    }
}

export class S32 : const Any & Printable & Hashable & Equatable<S32> & Comparable<S32> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn unaryMinus(self) -> S32
    export intrinsic nothrow operator fn bitwiseNot(self) -> S32

    export intrinsic operator fn plus(self, borrow summand: S32) -> S32
    export intrinsic operator fn minus(self, borrow operand: S32) -> S32
    export intrinsic operator fn times(self, borrow factor: S32) -> S32
    export intrinsic operator fn divideBy(self, borrow divisor: S32) -> S32
    export intrinsic nothrow fn rem(self, borrow divisor: S32) -> S32
    export fn pow(self, power: UWord) -> S32 {
        var result = 1 as S32
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> S32
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> S32
    export intrinsic nothrow fn arithmeticBitShiftRight(self, borrow amount: U8) -> S32
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: S32) -> S32
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: S32) -> S32
    export intrinsic nothrow operator fn `xor`(self, borrow other: S32) -> S32

    export override intrinsic nothrow operator fn compareTo(self, borrow other: S32) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: S32) -> Bool

    export nothrow fn abs(self) -> S32 = if (self < 0) -self else self.copy()

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32

    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic nothrow fn toSWord(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toS64().toString()
    export fn toString(self, base: UWord) -> String = self.toS64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toS64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toSWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: S32) -> own S32Range {
        if endExclusive == S32.min() {
            // effectively empty, this range also is
            return S32Range(0, -1)
        }

        return S32Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: S32) -> own S32Range = S32Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> S32

    export nothrow fn min() -> S32 = -2147483648
    export nothrow fn max() -> S32 = 2147483647

    export fn fromString(borrow string: String) -> S32 = S32.fromString(string, 10, "S32")
    export fn fromString(borrow string: String, base: UWord) -> S32 = S32.fromString(string, base, "S32")
    // @param typeName the type being parsed, for error messages; also used by SWord.fromString
    private fn fromString(borrow string: String, base: UWord, typeName: String) -> S32 {
        requireValidBase(base)
        isNegative = string.startsWith("-")
        hasSign = isNegative or string.startsWith("+")
        // S32.min() has no positive counterpart: a negative number can have a magnitude one larger than S32.max()
        maxMagnitude = if (isNegative) S32.max().asU32() + 1 else S32.max().asU32()
        magnitude = parseDigitsU32(string, base, hasSign, maxMagnitude, typeName)
        if not isNegative {
            return magnitude.asS32()
        }
        if magnitude > S32.max().asU32() {
            return S32.min()
        }
        return -(magnitude.asS32())
    }
}

export class U32 : const Any & Printable & Hashable & Equatable<U32> & Comparable<U32> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> U32

    export intrinsic operator fn plus(self, borrow summand: U32) -> U32
    export intrinsic operator fn minus(self, borrow operand: U32) -> U32
    export intrinsic operator fn times(self, borrow factor: U32) -> U32
    export intrinsic operator fn divideBy(self, borrow divisor: U32) -> U32
    export intrinsic nothrow fn rem(self, borrow divisor: U32) -> U32
    export fn pow(self, power: UWord) -> U32 {
        var result = 1 as U32
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> U32
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> U32
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: U32) -> U32
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: U32) -> U32
    export intrinsic nothrow operator fn `xor`(self, borrow other: U32) -> U32

    export override intrinsic nothrow operator fn compareTo(self, borrow other: U32) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: U32) -> Bool

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32

    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic nothrow fn toU64(self) -> U64
    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord
    export intrinsic nothrow fn toUWord(self) -> UWord
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic nothrow fn toF64(self) -> F64

    export fn toString(self) -> String = self.toU64().toString()
    export fn toString(self, base: UWord) -> String = self.toU64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toU64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toUWord().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: U32) -> own U32Range {
        if endExclusive == U32.min() {
            // effectively empty, this range also is
            return U32Range(1, 0)
        }

        return U32Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: U32) -> own U32Range = U32Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> U32

    export nothrow fn min() -> U32 = 0
    export nothrow fn max() -> U32 = 4294967295

    export fn fromString(borrow string: String) -> U32 = U32.fromString(string, 10, "U32")
    export fn fromString(borrow string: String, base: UWord) -> U32 = U32.fromString(string, base, "U32")
    // @param typeName the type being parsed, for error messages; also used by UWord.fromString
    private fn fromString(borrow string: String, base: UWord, typeName: String) -> U32 {
        requireValidBase(base)
        // -0 is rejected, too: a minus sign never makes sense for an unsigned number
        if string.startsWith("-") {
            throw NumberFormatException(string + " is negative, " + typeName + " cannot represent it")
        }
        return parseDigitsU32(string, base, string.startsWith("+"), U32.max(), typeName)
    }
}

export class S64 : const Any & Printable & Hashable & Equatable<S64> & Comparable<S64> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn unaryMinus(self) -> S64
    export intrinsic nothrow operator fn bitwiseNot(self) -> S64

    export intrinsic operator fn plus(self, borrow summand: S64) -> S64
    export intrinsic operator fn minus(self, borrow operand: S64) -> S64
    export intrinsic operator fn times(self, borrow factor: S64) -> S64
    export intrinsic operator fn divideBy(self, borrow divisor: S64) -> S64
    export intrinsic nothrow fn rem(self, borrow divisor: S64) -> S64
    export fn pow(self, power: UWord) -> S64 {
        var result = 1 as S64
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> S64
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> S64
    export intrinsic nothrow fn arithmeticBitShiftRight(self, borrow amount: U8) -> S64
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: S64) -> S64
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: S64) -> S64
    export intrinsic nothrow operator fn `xor`(self, borrow other: S64) -> S64

    export override intrinsic nothrow operator fn compareTo(self, borrow other: S64) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: S64) -> Bool

    export nothrow fn abs(self) -> S64 = if (self < 0) -self else self.copy()

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic fn asF64(self) -> F64
    export intrinsic nothrow fn toF64Lossy(self) -> F64

    // the magnitude is computed in U64, because -S64.min() does not fit S64
    export fn toString(self) -> String = if (self >= 0) self.asU64().toString() else (self.toU64Lossy().bitwiseNot() + 1).toString(true)
    export fn toString(self, base: UWord) -> String = if (self >= 0) self.asU64().toString(base) else (self.toU64Lossy().bitwiseNot() + 1).toString(base, true)

    export override fn printTo(self, borrow stream: mut PrintStream) {
        if self < 0 {
            (self.toU64Lossy().bitwiseNot() + 1).printTo(stream, true)
        } else {
            self.asU64().printTo(stream, false)
        }
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        self.toU64Lossy().hashInto(state)
    }

    export operator fn rangeToExclusive(capture self, endExclusive: S64) -> own S64Range {
        if endExclusive == S64.min() {
            // effectively empty, this range also is
            return S64Range(0, -1)
        }

        return S64Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: S64) -> own S64Range = S64Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> S64

    export nothrow fn min() -> S64 = -9223372036854775808
    export nothrow fn max() -> S64 = 9223372036854775807

    export fn fromString(borrow string: String) -> S64 = S64.fromString(string, 10, "S64")
    export fn fromString(borrow string: String, base: UWord) -> S64 = S64.fromString(string, base, "S64")
    // @param typeName the type being parsed, for error messages; also used by SWord.fromString
    private fn fromString(borrow string: String, base: UWord, typeName: String) -> S64 {
        requireValidBase(base)
        isNegative = string.startsWith("-")
        hasSign = isNegative or string.startsWith("+")
        // S64.min() has no positive counterpart: a negative number can have a magnitude one larger than S64.max()
        maxMagnitude = if (isNegative) S64.max().asU64() + 1 else S64.max().asU64()
        magnitude = parseDigitsU64(string, base, hasSign, maxMagnitude, typeName)
        if not isNegative {
            return magnitude.asS64()
        }
        if magnitude > S64.max().asU64() {
            return S64.min()
        }
        return -(magnitude.asS64())
    }
}

export class U64 : const Any & Printable & Hashable & Equatable<U64> & Comparable<U64> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> U64

    export intrinsic operator fn plus(self, borrow summand: U64) -> U64
    export intrinsic operator fn minus(self, borrow operand: U64) -> U64
    export intrinsic operator fn times(self, borrow factor: U64) -> U64
    export intrinsic operator fn divideBy(self, borrow divisor: U64) -> U64
    export intrinsic nothrow fn rem(self, borrow divisor: U64) -> U64
    export fn pow(self, power: UWord) -> U64 {
        var result = 1 as U64
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> U64
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> U64
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: U64) -> U64
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: U64) -> U64
    export intrinsic nothrow operator fn `xor`(self, borrow other: U64) -> U64

    export override intrinsic nothrow operator fn compareTo(self, borrow other: U64) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: U64) -> Bool

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic fn asS64(self) -> S64
    export intrinsic nothrow fn toS64Lossy(self) -> S64
    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord
    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic fn asF64(self) -> F64
    export intrinsic nothrow fn toF64Lossy(self) -> F64

    export fn toString(self) -> String = self.toString(false)
    export fn toString(self, base: UWord) -> String = self.toString(base, false)

    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.printTo(stream, false)
    }

    private fn printTo(self, borrow stream: mut PrintStream, addMinusSign: Bool) {
        stream.put(self.toString(addMinusSign))
    }
    
    private fn toString(self: U64, addMinusSign: Bool) -> const String = self.toString(10, addMinusSign)

    private fn toString(self: U64, base: UWord, addMinusSign: Bool) -> const String {
        requireValidBase(base)
        if self == 0 {
            return "0"
        }

        // 2^64-1 in base 2, plus a sign, is at most 65 chars
        var buf: own _ = Array.new::<S8>(65, SPACE_CODEPOINT)
        var insertionIndex: UWord = buf.size
        var remainingNumber = self.copy()
        baseU64 = base.toU64()
        while remainingNumber != 0 {
            set insertionIndex = insertionIndex - 1
            digitAsNumber = remainingNumber.rem(baseU64)
            digitCodepoint = DIGIT_CODEPOINTS_FOR_TO_STRING[digitAsNumber.asUWord()]
            set buf[insertionIndex] = digitCodepoint

            set remainingNumber = remainingNumber / baseU64
        }

        if addMinusSign {
            set insertionIndex = insertionIndex - 1
            set buf[insertionIndex] = MINUS_SIGN_CODEPOINT
        }

        return String.fromUtf8(buf.sliceOrPanic::<const Array<S8>>(insertionIndex, buf.size))
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        if U64.max() == UWord.max().toU64() {
            state.addRaw(self.toUWordLossy())
        } else {
            state.addRaw(self.logicalBitShiftRight(32).toUWordLossy())
            state.addRaw(self.toUWordLossy())
        }
    }

    export operator fn rangeToExclusive(capture self, endExclusive: U64) -> own U64Range {
        if endExclusive == U64.min() {
            // effectively empty, this range also is
            return U64Range(1, 0)
        }

        return U64Range(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: U64) -> own U64Range = U64Range(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> U64

    export nothrow fn min() -> U64 = 0
    export nothrow fn max() -> U64 = 18446744073709551615

    export fn fromString(borrow string: String) -> U64 = U64.fromString(string, 10, "U64")
    export fn fromString(borrow string: String, base: UWord) -> U64 = U64.fromString(string, base, "U64")
    // @param typeName the type being parsed, for error messages; also used by UWord.fromString
    private fn fromString(borrow string: String, base: UWord, typeName: String) -> U64 {
        requireValidBase(base)
        // -0 is rejected, too: a minus sign never makes sense for an unsigned number
        if string.startsWith("-") {
            throw NumberFormatException(string + " is negative, " + typeName + " cannot represent it")
        }
        return parseDigitsU64(string, base, string.startsWith("+"), U64.max(), typeName)
    }
}

export class SWord : const Any & Printable & Hashable & Equatable<SWord> & Comparable<SWord> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn unaryMinus(self) -> SWord
    export intrinsic nothrow operator fn bitwiseNot(self) -> SWord

    export intrinsic operator fn plus(self, borrow summand: SWord) -> SWord
    export intrinsic operator fn minus(self, borrow operand: SWord) -> SWord
    export intrinsic operator fn times(self, borrow factor: SWord) -> SWord
    export intrinsic operator fn divideBy(self, borrow divisor: SWord) -> SWord
    export intrinsic nothrow fn rem(self, borrow divisor: SWord) -> SWord
    export fn pow(self, power: UWord) -> SWord {
        var result = 1 as SWord
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> SWord
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> SWord
    export intrinsic nothrow fn arithmeticBitShiftRight(self, borrow amount: U8) -> SWord
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: SWord) -> SWord
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: SWord) -> SWord
    export intrinsic nothrow operator fn `xor`(self, borrow other: SWord) -> SWord

    export override intrinsic nothrow operator fn compareTo(self, borrow other: SWord) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: SWord) -> Bool

    export intrinsic fn asUWord(self) -> UWord
    export intrinsic nothrow fn toUWordLossy(self) -> UWord

    export nothrow fn abs(self) -> SWord = if (self < 0) -self else self.copy()

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic nothrow fn toS64(self) -> S64
    export intrinsic fn asU64(self) -> U64
    export intrinsic nothrow fn toU64Lossy(self) -> U64
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic fn asF64(self) -> F64
    export intrinsic nothrow fn toF64Lossy(self) -> F64

    export fn toString(self) -> String = self.toS64().toString()
    export fn toString(self, base: UWord) -> String = self.toS64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toS64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        state.addRaw(self.toUWordLossy())
    }

    export operator fn rangeToExclusive(capture self, endExclusive: SWord) -> own SWordRange {
        if endExclusive == SWord.min() {
            // effectively empty, this range also is
            return SWordRange(0, -1)
        }

        return SWordRange(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: SWord) -> own SWordRange = SWordRange(self, endInclusive)

    export override nothrow intrinsic fn copy(self) -> SWord

    export intrinsic nothrow fn min() -> SWord
    export intrinsic nothrow fn max() -> SWord

    export fn fromString(borrow string: String) -> SWord = SWord.fromString(string, 10)
    // the backend implements this with the private S32.fromString or S64.fromString, whichever is as wide as SWord on the
    // target, passing "SWord" as the typeName
    export intrinsic fn fromString(borrow string: String, base: UWord) -> SWord
}

export class UWord : const Any & Printable & Hashable & Equatable<UWord> & Comparable<UWord> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> UWord

    export intrinsic operator fn plus(self, borrow summand: UWord) -> UWord
    export intrinsic operator fn minus(self, borrow operand: UWord) -> UWord
    export intrinsic operator fn times(self, borrow factor: UWord) -> UWord
    export intrinsic operator fn divideBy(self, borrow dividend: UWord) -> UWord
    export intrinsic nothrow fn rem(self, borrow divisor: UWord) -> UWord
    export fn pow(self, power: UWord) -> UWord {
        var result = 1 as UWord
        foreach _ in 0..<power {
            set result = result * self
        }
        return result
    }
    
    export intrinsic nothrow fn bitShiftLeft(self, borrow amount: U8) -> UWord
    export intrinsic nothrow fn logicalBitShiftRight(self, borrow amount: U8) -> UWord
    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: UWord) -> UWord
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: UWord) -> UWord
    export intrinsic nothrow operator fn `xor`(self, borrow other: UWord) -> UWord

    export override intrinsic nothrow operator fn compareTo(self, borrow other: UWord) -> S8
    export override intrinsic nothrow operator fn equals(self, borrow other: UWord) -> Bool

    export intrinsic fn asSWord(self) -> SWord
    export intrinsic nothrow fn toSWordLossy(self) -> SWord

    export intrinsic fn asS8(self) -> S8
    export intrinsic nothrow fn toS8Lossy(self) -> S8
    export intrinsic fn asU8(self) -> U8
    export intrinsic nothrow fn toU8Lossy(self) -> U8
    export intrinsic fn asS16(self) -> S16
    export intrinsic nothrow fn toS16Lossy(self) -> S16
    export intrinsic fn asU16(self) -> U16
    export intrinsic nothrow fn toU16Lossy(self) -> U16
    export intrinsic fn asS32(self) -> S32
    export intrinsic nothrow fn toS32Lossy(self) -> S32
    export intrinsic fn asU32(self) -> U32
    export intrinsic nothrow fn toU32Lossy(self) -> U32
    export intrinsic fn asS64(self) -> S64
    export intrinsic nothrow fn toS64Lossy(self) -> S64
    export intrinsic nothrow fn toU64(self) -> U64
    export intrinsic fn asF32(self) -> F32
    export intrinsic nothrow fn toF32Lossy(self) -> F32
    export intrinsic fn asF64(self) -> F64
    export intrinsic nothrow fn toF64Lossy(self) -> F64

    export operator fn rangeToExclusive(capture self, endExclusive: UWord) -> own UWordRange {
        if endExclusive == 0 {
            // effectively empty, this range also is
            return UWordRange(1, 0)
        }

        return UWordRange(self, endExclusive - 1)
    }
    export operator fn rangeToInclusive(capture self, endInclusive: UWord) -> own UWordRange = UWordRange(self, endInclusive)

    export fn toString(self) -> String = self.toU64().toString()
    export fn toString(self, base: UWord) -> String = self.toU64().toString(base)
    export override fn printTo(self, borrow stream: mut PrintStream) {
        self.toU64().printTo(stream)
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        state.addRaw(self.copy())
    }

    export override nothrow intrinsic fn copy(self) -> UWord

    export nothrow fn min() -> UWord = 0
    export nothrow intrinsic fn max() -> UWord

    export fn fromString(borrow string: String) -> UWord = UWord.fromString(string, 10)
    // the backend implements this with the private U32.fromString or U64.fromString, whichever is as wide as UWord on the
    // target, passing "UWord" as the typeName
    export intrinsic fn fromString(borrow string: String, base: UWord) -> UWord
}

export class Bool : const Any & Printable & Hashable & Equatable<Bool> & Copyable {
    private nothrow constructor {}

    export intrinsic nothrow operator fn bitwiseNot(self) -> Bool

    export intrinsic nothrow operator fn bitwiseAnd(self, borrow other: Bool) -> Bool
    export intrinsic nothrow operator fn bitwiseOr(self, borrow other: Bool) -> Bool
    export intrinsic nothrow operator fn `xor`(self, borrow other: Bool) -> Bool
    export override intrinsic nothrow operator fn equals(self, borrow other: Bool) -> Bool

    export override fn printTo(self, borrow stream: mut PrintStream) {
        stream.put(self.toString())
    }

    export override fn hashInto(self, borrow state: mut HashState<*>) {
        state.addRaw(if (self) 1 else 0)
    }

    export override nothrow intrinsic fn copy(self) -> Bool

    export nothrow fn toString(self) -> String = if (self) "true" else "false"
}

export class Array<Element> : Iterable<Element> {
    export size: UWord = init

    private nothrow constructor {}

    export operator intrinsic fn getAtIndex(self: read _<out Element>, borrow index: UWord) -> Element
    export operator intrinsic fn setAtIndex(self: mut _<in Element>, borrow index: UWord, value: Element) -> Unit
    export operator fn getAtIndex<A : read Array<out Any?>>(capture self: A, borrow range: read UWordRange) -> A = self.slice(range.start, range.endInclusive + 1)
    
    export nothrow intrinsic fn getOrPanic(self: read _<out Element>, borrow index: UWord) -> Element
    export nothrow intrinsic fn setOrPanic(self: mut _<in Element>, borrow index: UWord, value: Element) -> Unit

    export operator intrinsic fn slice<A : read Array<out Any?>>(capture self: A, fromIndex: UWord, toIndexExclusive: UWord) -> A
    export nothrow intrinsic fn sliceOrPanic<A : read Array<out Any?>>(capture self: A, fromIndex: UWord, toIndexExclusive: UWord) -> A

    export nothrow intrinsic fn new<T>(borrow size: UWord, initialValue: T) -> own Array<T>
    export nothrow intrinsic fn empty<T>() -> own Array<T>

    // the elements as read through source
    export nothrow fn copy<^m, T>(borrow source: ^m Array<out T>, borrow sourceOffset: UWord, borrow dest: mut Array<in ^m T>, borrow destOffset: UWord, borrow length: UWord) {
        sourceEnd = sourceOffset.plusModulo(length)
        if sourceEnd < sourceOffset or sourceEnd > source.size {
            panic("length overflows source")
        }

        destEnd = destOffset.plusModulo(length)
        if destEnd < destOffset or destEnd > dest.size {
            panic("length overflows dest")
        }

        if length == 0 {
            return
        }

        // this is defensive against overlaps in the same array
        // todo: add an optimization for when the two arrays are guaranteed to be distinct
        tmp: mut _ = Array.new::<^m T>(length, source.getOrPanic(sourceOffset))
        var i = 1 as UWord
        while i < length {
            tmp.setOrPanic(i, source.getOrPanic(sourceOffset.plusModulo(i)))
            set i = i.plusModulo(1 as UWord)
        }
        set i = 0
        while i < length {
            dest.setOrPanic(destOffset.plusModulo(i), tmp.getOrPanic(i))
            set i = i.plusModulo(1 as UWord)
        }
    }

    export override fn asRange<^m>(capture self: ^m _) -> own ArrayRange<^m, Element> = ArrayRange(self)
    
    // TODO: equals. Due to lack of a Any::equals (and its good that this isn't present!!)
    // this needs the equals fn as a parameter. The signature would be
    // fn Array<T>.equals(self, borrow other: Array<T>, equals: (T, T) -> Bool) -> Bool
    // and could be invoked like so:
    // str1.utf8Bytes.equals(str2.utf8Bytes, U8::equals)
    // and, since there is emerge.core.Equatable, there could also be:
    // fn Array<T : Equatable<T>>.equals(self, borrow other: Array<out T>) -> Bool
}

export class ArrayIndexOutOfBoundsError : Error {
    export invalidIndex: UWord = init
    
    export nothrow constructor {
        mixin ThrowableTrait(null)
    }
}

export class NumberFormatException : Throwable {
    private _msg: String = init

    export nothrow constructor {
        mixin ThrowableTrait(self._msg)
    }
}

private SPACE_CODEPOINT: S8 = 32
private MINUS_SIGN_CODEPOINT: S8 = 45
private DIGIT_CODEPOINTS_FOR_TO_STRING: Array<S8> = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]

private fn requireValidBase(base: UWord) {
    if not (base in 2..<17) {
        throw ContractViolationError("base must be in 2..16")
    }
}

// @param hasSign whether [string] starts with a + or -
private fn requireDigits(borrow string: String, hasSign: Bool) {
    if string.size == 0 {
        throw NumberFormatException("Cannot parse an empty string")
    }
    if hasSign and string.size == 1 {
        throw NumberFormatException("Got only a " + string + " and no digits as input")
    }
}

// Parses the digits of [string] in [base] with Horner's method, checking for overflow before each step.
// @param base must be in 2..16, see [requireValidBase]
// @param skipSign whether [string] starts with a + or -, which is then not parsed as a digit
// @param maxValue the largest value the result may have
// @param typeName the type being parsed, for error messages
private fn parseDigitsU64(borrow string: String, base: UWord, skipSign: Bool, maxValue: U64, typeName: String) -> U64 {
    requireDigits(string, skipSign)

    baseU64 = base.toU64()
    // the largest value that can be multiplied by base without exceeding maxValue
    limitBeforeShift = maxValue / baseU64
    var value = 0 as U64
    var isAtSign = skipSign
    foreach codepoint in string {
        if isAtSign {
            set isAtSign = false
            continue
        }
        digitValue = codepointDigitValue(codepoint, base).toU64()
        if digitValue >= baseU64 {
            throw NumberFormatException("Codepoint " + codepoint + " not in range of base " + base)
        }

        // value = value * baseU64 + digitValue
        if value > limitBeforeShift {
            throw NumberFormatException(string + " is out of range for " + typeName)
        }
        set value = value * baseU64
        if digitValue > maxValue - value {
            throw NumberFormatException(string + " is out of range for " + typeName)
        }
        set value = value + digitValue
    }

    return value
}

// Same as [parseDigitsU64], but with 32-bit arithmetic only, which is cheaper on 32-bit targets
private fn parseDigitsU32(borrow string: String, base: UWord, skipSign: Bool, maxValue: U32, typeName: String) -> U32 {
    requireDigits(string, skipSign)

    baseU32 = base.asU32()
    // the largest value that can be multiplied by base without exceeding maxValue
    limitBeforeShift = maxValue / baseU32
    var value = 0 as U32
    var isAtSign = skipSign
    foreach codepoint in string {
        if isAtSign {
            set isAtSign = false
            continue
        }
        digitValue = codepointDigitValue(codepoint, base)
        if digitValue >= baseU32 {
            throw NumberFormatException("Codepoint " + codepoint + " not in range of base " + base)
        }

        // value = value * baseU32 + digitValue
        if value > limitBeforeShift {
            throw NumberFormatException(string + " is out of range for " + typeName)
        }
        set value = value * baseU32
        if digitValue > maxValue - value {
            throw NumberFormatException(string + " is out of range for " + typeName)
        }
        set value = value + digitValue
    }

    return value
}

private fn codepointDigitValue(codepoint: U32, base: UWord) -> U32 {
    if codepoint >= 48 and codepoint <= 57 {
        return codepoint - 48
    }
    // uppercase A-F
    if codepoint >= 65 and codepoint <= 70 {
        return codepoint - 65 + 10
    }
    // lowercase a-f
    if codepoint >= 97 and codepoint <= 102 {
        return codepoint - 97 + 10
    }

    throw NumberFormatException("Codepoint " + codepoint + " not in range of base " + base)
}
