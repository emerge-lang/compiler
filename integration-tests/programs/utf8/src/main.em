package utf8

import emerge.std.io.StandardOut
import emerge.platform.World
import emerge.std.io.PrintStream

// the byte values are easier to read as U8 literals
fn toS8(borrow unsigned: read Array<U8>) -> own Array<S8> {
    signed: own Array<S8> = Array.new(unsigned.size, 0 as S8)
    var i: UWord = 0
    while i < unsigned.size {
        set signed[i] = unsigned[i].toS8Lossy()
        set i = i + 1
    }
    return signed
}

fn check(stdout: mut PrintStream, description: String, borrow data: read Array<U8>) {
    try {
        str = String.fromUtf8(toS8(data))
        var codepoints: String = ""
        foreach codepoint in str {
            set codepoints = codepoints + " " + codepoint.toString()
        }
        stdout.println(description + ": valid," + codepoints)
        if String.fromCodepoints(str) != str {
            stdout.println("BUG: encodes to something else")
        }
    } catch e {
        stdout.println(description + ": invalid, " + (e.message ?: "?"))
    }
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    check(stdout, "ascii", [0x41, 0x7F])
    check(stdout, "smallest 2-byte", [0xC2, 0x80])
    check(stdout, "largest 2-byte", [0xDF, 0xBF])
    check(stdout, "smallest 3-byte", [0xE0, 0xA0, 0x80])
    check(stdout, "below the surrogates", [0xED, 0x9F, 0xBF])
    check(stdout, "above the surrogates", [0xEE, 0x80, 0x80])
    check(stdout, "largest 3-byte", [0xEF, 0xBF, 0xBF])
    check(stdout, "smallest 4-byte", [0xF0, 0x90, 0x80, 0x80])
    check(stdout, "largest codepoint", [0xF4, 0x8F, 0xBF, 0xBF])

    check(stdout, "lone continuation byte", [0x80])
    check(stdout, "ascii instead of a continuation byte", [0xC3, 0x41])
    check(stdout, "lead byte instead of a continuation byte", [0xE2, 0x82, 0xC3, 0xA4])
    check(stdout, "truncated", [0xE2, 0x82])
    check(stdout, "invalid lead byte F8", [0xF8, 0x88, 0x80, 0x80, 0x80])
    check(stdout, "invalid lead byte FF", [0xFF])

    check(stdout, "overlong 2-byte C0", [0xC0, 0xAF])
    check(stdout, "overlong 2-byte C1", [0xC1, 0xBF])
    check(stdout, "overlong 3-byte", [0xE0, 0x80, 0xAF])
    check(stdout, "largest overlong 3-byte", [0xE0, 0x9F, 0xBF])
    check(stdout, "overlong 4-byte", [0xF0, 0x80, 0x80, 0xAF])
    check(stdout, "largest overlong 4-byte", [0xF0, 0x8F, 0xBF, 0xBF])
    check(stdout, "overlong after valid codepoints", [0x41, 0xC3, 0xA4, 0xC0, 0xAF])

    check(stdout, "smallest surrogate", [0xED, 0xA0, 0x80])
    check(stdout, "largest surrogate", [0xED, 0xBF, 0xBF])
    check(stdout, "surrogate pair", [0xED, 0xA0, 0xBD, 0xED, 0xB8, 0x80])

    check(stdout, "beyond the unicode range", [0xF4, 0x90, 0x80, 0x80])
    check(stdout, "beyond the unicode range, lead byte F5", [0xF5, 0x80, 0x80, 0x80])
    check(stdout, "largest 4-byte pattern", [0xF7, 0xBF, 0xBF, 0xBF])
}
