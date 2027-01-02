package conversions

import emerge.platform.World
import emerge.std.io.StandardOut

export fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // lossless conversions
    stdout.println("(-1 as S8).toS16() = " + (-1 as S8).toS16().toString())
    stdout.println("(-1 as S8).toS64() = " + (-1 as S8).toS64().toString())
    stdout.println("(127 as U8).toS16() = " + (127 as U8).toS16().toString())
    stdout.println("(255 as U8).toU64() = " + (255 as U8).toU64().toString())
    stdout.println("(65535 as U16).toU32() = " + (65535 as U16).toU32().toString())
    stdout.println("(65535 as U16).toS64() = " + (65535 as U16).toS64().toString())
    stdout.println("S32.min().toS64() = " + S32.min().toS64().toString())
    stdout.println("(4294967295 as U32).toS64() = " + (4294967295 as U32).toS64().toString())
    stdout.println("(4294967295 as U32).toUWord() = " + (4294967295 as U32).toUWord().toString())
    stdout.println("UWord.max().toU64() = " + UWord.max().toU64().toString())
    stdout.println("SWord.min().toS64() = " + SWord.min().toS64().toString())
    stdout.println("SWord.max().toS64() = " + SWord.max().toS64().toString())

    // checked conversions, at the limits of the target on both sides
    stdout.println("(127 as S32).asS8() = " + (127 as S32).asS8().toString())
    stdout.println("(-128 as S32).asS8() = " + (-128 as S32).asS8().toString())
    stdout.println("(255 as U32).asU8() = " + (255 as U32).asU8().toString())
    stdout.println("(127 as U8).asS8() = " + (127 as U8).asS8().toString())
    stdout.println("(5 as S8).asU16() = " + (5 as S8).asU16().toString())
    stdout.println("(128 as S32).asU8() = " + (128 as S32).asU8().toString())
    stdout.println("(44 as U32).asS8() = " + (44 as U32).asS8().toString())
    stdout.println("(42 as S16).asU16() = " + (42 as S16).asU16().toString())

    // lossy conversions: truncation, sign extension and the sign change at equal width
    stdout.println("(-1 as S8).toU16Lossy() = " + (-1 as S8).toU16Lossy().toString())
    stdout.println("(-1 as S8).toU8Lossy() = " + (-1 as S8).toU8Lossy().toString())
    stdout.println("(300 as U32).toU8Lossy() = " + (300 as U32).toU8Lossy().toString())
    stdout.println("(200 as U32).toS8Lossy() = " + (200 as U32).toS8Lossy().toString())
    stdout.println("(255 as U8).toS8Lossy() = " + (255 as U8).toS8Lossy().toString())
    stdout.println("(65535 as U16).toS16Lossy() = " + (65535 as U16).toS16Lossy().toString())
    stdout.println("(-1 as S8).toU64Lossy() = " + (-1 as S8).toU64Lossy().toString())
    stdout.println("(-1 as S16).toU32Lossy() = " + (-1 as S16).toU32Lossy().toString())
    stdout.println("(9223372036854775807 as S64).toS32Lossy() = " + (9223372036854775807 as S64).toS32Lossy().toString())
    stdout.println("(4294967296 as U64).toU32Lossy() = " + (4294967296 as U64).toU32Lossy().toString())

    // conversions that depend on the width of the word on the target
    if UWord.max().toU64() == U64.max() {
        // 64-bit target
        stdout.println("(4294967295 as UWord).asU32() = " + (4294967295 as UWord).asU32().toString())
        stdout.println("(4294967296 as UWord).toU32Lossy() = " + (4294967296 as U64).asUWord().toU32Lossy().toString())
        stdout.println("(9223372036854775807 as S64).asSWord() = " + (9223372036854775807 as S64).asSWord().toString())
        stdout.println("(-2147483649 as S64).toS32Lossy() = " + (-2147483649 as S64).toS32Lossy().toString())
        stdout.println("(18446744073709551615 as U64).asUWord() = " + (18446744073709551615 as U64).asUWord().toString())
    } else {
        // 32-bit target
        stdout.println("(4294967295 as UWord).toU32Lossy() = " + (4294967295 as UWord).toU32Lossy().toString())
        stdout.println("(9223372036854775807 as S64).toSWordLossy() = " + (9223372036854775807 as S64).toSWordLossy().toString())
        stdout.println("(18446744073709551615 as U64).toUWordLossy() = " + (18446744073709551615 as U64).toUWordLossy().toString())
    }

    // conversions to and from the float types
    stdout.println("(100 as S32).toF64().asS64() = " + (100 as S32).toF64().asS64().toString())
    stdout.println("(100 as S16).toF32().toF64().asS64() = " + (100 as S16).toF32().toF64().asS64().toString())
    stdout.println("(16777216 as U32).asF32().toU32Lossy() = " + (16777216 as U32).asF32().toU32Lossy().toString())
    stdout.println("(16777217 as U32).toF32Lossy().toU32Lossy() = " + (16777217 as U32).toF32Lossy().toU32Lossy().toString())
    stdout.println("(2 power 53).asF64().asS64() = " + (2 as U64).pow(53).asF64().asS64().toString())
    stdout.println("(2 power 53 + 1).toF64Lossy().asS64() = " + ((2 as U64).pow(53) + 1).toF64Lossy().asS64().toString())
    stdout.println("U64.max().toF64Lossy().toU64Lossy() = " + U64.max().toF64Lossy().toU64Lossy().toString())
    stdout.println("(5 as S8).toF64().asF32().asS64() = " + (5 as S8).toF64().asF32().asS64().toString())
    stdout.println("(5 as S8).toF64().toF32Lossy().asS64() = " + (5 as S8).toF64().toF32Lossy().asS64().toString())
    stdout.println("(-5 as S8).toF32().asS64() = " + (-5 as S8).toF32().asS64().toString())

    // formatting integers in bases from 2 through 16
    stdout.println("(-127 as S8).toString(16) = " + (-127 as S8).toString(16))
    stdout.println("(255 as U8).toString(16) = " + (255 as U8).toString(16))
    stdout.println("S16.min().toString(16) = " + S16.min().toString(16))
    stdout.println("U16.max().toString(16) = " + U16.max().toString(16))
    stdout.println("S32.min().toString(16) = " + S32.min().toString(16))
    stdout.println("(127 as U32).toString(8) = " + (127 as U32).toString(8))
    stdout.println("(127 as U32).toString(3) = " + (127 as U32).toString(3))
    stdout.println("S64.min().toString(2) = " + S64.min().toString(2))
    stdout.println("U64.max().toString(2) = " + U64.max().toString(2))
    stdout.println("U64.max().toString() = " + U64.max().toString())
    stdout.println("U64.max().toString(16) = " + U64.max().toString(16))
    stdout.println("S64.min().toString() = " + S64.min().toString())
    stdout.println("S64.min().toString(16) = " + S64.min().toString(16))
    stdout.println("(-127 as SWord).toString(8) = " + (-127 as SWord).toString(8))
    stdout.println("(255 as UWord).toString(16) = " + (255 as UWord).toString(16))
    stdout.println("(0 as U64).toString(2) = " + (0 as U64).toString(2))
    stdout.println("(42 as S32).toString(10) = " + (42 as S32).toString(10))
}
