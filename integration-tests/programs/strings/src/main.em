package strings

import emerge.std.io.StandardOut
import emerge.std.io.PrintStream
import emerge.std.collections.ArrayList
import emerge.core.range.Iterable
import emerge.core.utf8.InvalidCodepointException
import emerge.core.unicode.isWhitespace
import emerge.platform.World

class StringBaseLifetime {
    weakBase: Weak<const Array<S8>> = init
    strongString: String = init
}

fn ordinaryStringBaseLifetime(makeEmpty: Bool) -> mut StringBaseLifetime {
    text: String = if (makeEmpty) " " + "\t" else "  " + "ä€😀" + "  "
    weakBase = Weak::<const Array<S8>>(text.utf8Data)
    strongString = text.trim()
    return StringBaseLifetime(weakBase, strongString)
}

fn trimmedStringBaseLifetime(makeEmpty: Bool) -> mut StringBaseLifetime {
    text: String = if (makeEmpty) " " + "\t" else "  " + "ä€😀" + "  "
    weakBase = Weak::<const Array<S8>>(text.utf8Data)
    strongString = text.trim().trimmed()
    return StringBaseLifetime(weakBase, strongString)
}

fn trimmedLifetimeTests(stdout: mut PrintStream) {
    ordinary = ordinaryStringBaseLifetime(false)
    if isNull(ordinary.weakBase.toStrongOrNull()) {
        stdout.println("BUG: trim lost its base")
    } else {
        stdout.println("trim keeps its base")
    }
    stdout.println("trim result: " + describe(ordinary.strongString))

    trimmed = trimmedStringBaseLifetime(false)
    if isNull(trimmed.weakBase.toStrongOrNull()) {
        stdout.println("trimmed string releases its base")
    } else {
        stdout.println("BUG: trimmed string keeps its base")
    }
    stdout.println("trimmed result: " + describe(trimmed.strongString))

    ordinaryEmpty = ordinaryStringBaseLifetime(true)
    if isNull(ordinaryEmpty.weakBase.toStrongOrNull()) {
        stdout.println("BUG: empty trim lost its base")
    } else {
        stdout.println("empty trim keeps its base")
    }
    stdout.println(ordinaryEmpty.strongString.size.toString())

    trimmedEmpty = trimmedStringBaseLifetime(true)
    if isNull(trimmedEmpty.weakBase.toStrongOrNull()) {
        stdout.println("empty trimmed string releases its base")
    } else {
        stdout.println("BUG: empty trimmed string keeps its base")
    }
    stdout.println(trimmedEmpty.strongString.size.toString())
}

fn show(index: UWord?) -> String = index?.toString() ?: "null"

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    ascii = "hello, world"
    stdout.println("ascii size: " + ascii.size.toString())
    stdout.println("substring(0, 5): [" + ascii.substring(0, 5) + "]")
    stdout.println("[7..<$]: [" + ascii[7..<$] + "]")
    stdout.println("[3..<3]: [" + ascii[3..<3] + "]")
    stdout.println("indexOf world: " + show(ascii.indexOf("world")))
    stdout.println("indexOf o: " + show(ascii.indexOf("o")))
    stdout.println("indexOf xyz: " + show(ascii.indexOf("xyz")))
    stdout.println("indexOf empty: " + show(ascii.indexOf("")))
    stdout.println("indexOf in empty: " + show("".indexOf("a")))
    stdout.println("indexOf longer: " + show("ab".indexOf("abc")))
    stdout.println("endsWith world: " + ascii.endsWith("world").toString())
    stdout.println("endsWith hello: " + ascii.endsWith("hello").toString())
    stdout.println("endsWith empty: " + ascii.endsWith("").toString())
    stdout.println("endsWith longer: " + "ab".endsWith("xab").toString())
    stdout.println("world in: " + ("world" in ascii).toString())
    stdout.println("World in: " + ("World" in ascii).toString())

    // a is 1 byte, ä 2, € 3, 😀 4
    mixed = "aä€😀b"
    stdout.println("mixed size: " + mixed.size.toString() + ", bytes: " + mixed.utf8Data.size.toString())
    stdout.println("[1..<4]: [" + mixed[1..<4] + "]")
    stdout.println("[3..<$]: [" + mixed[3..<$] + "]")
    range = 2..<4
    stdout.println("[range 2..<4]: [" + mixed[range] + "]")
    stdout.println("[1..<$][1..<3]: [" + mixed[1..<$][1..<3] + "], size " + mixed[1..<$][1..<3].size.toString())
    stdout.println("fromUtf8 size: " + String.fromUtf8(mixed.utf8Data).size.toString())
    stdout.println("concatenated size: " + (mixed + mixed).size.toString())
    stdout.println("indexOf €: " + show(mixed.indexOf("€")))
    stdout.println("indexOf b: " + show(mixed.indexOf("b")))
    stdout.println("indexOf 😀b: " + show(mixed.indexOf("😀b")))
    stdout.println("endsWith 😀b: " + mixed.endsWith("😀b").toString())
    stdout.println("€😀 in: " + ("€😀" in mixed).toString())

    // e followed by the combining circumflex U+0302, vs. the precomposed ê U+00EA
    decomposed = String.fromUtf8([101, -52, -126])
    precomposed = "ê"
    stdout.println("decomposed size: " + decomposed.size.toString())
    stdout.println("precomposed size: " + precomposed.size.toString())
    stdout.println("decomposed startsWith e: " + decomposed.startsWith("e").toString())
    stdout.println("decomposed equals precomposed: " + (decomposed == precomposed).toString())
    stdout.println("[1..<$] bytes: " + decomposed[1..<$].utf8Data.size.toString())

    // ä is U+E4, € U+20AC, 😀 U+1F600
    escapes = "\"\\\u{61}\u{E4}\u{20AC}\u{1F600}\0"
    stdout.println("escapes [0..<2]: [" + escapes[0..<2] + "]")
    stdout.println("escapes [2..<6] equals aä€😀: " + (escapes[2..<6] == "aä€😀").toString())
    stdout.println("escapes size: " + escapes.size.toString() + ", bytes: " + escapes.utf8Data.size.toString())
    stdout.println("escapes last byte: " + escapes.utf8Data[$ - 1].toString())

    codepointAccess(stdout)
    fromCodepoints(stdout)
    trimming(stdout)
    trimmedLifetimeTests(stdout)
    splitting(stdout)
    replacing(stdout)
}

// the size is stored, so it can be wrong even if the text is right
fn describe(s: String) -> String {
    var actualSize: UWord = 0
    foreach _ in s {
        set actualSize += 1
    }
    return "[" + s + "]" + (if (s.size == actualSize) "" else " BUG: wrong size " + s.size.toString())
}

fn describeAll(parts: Iterable<String>) -> String {
    descriptions: mut _ = ArrayList::<String>()
    foreach part in parts {
        descriptions.append(describe(part))
    }
    return descriptions.join(" ")
}

HASH = "#"[0]

nothrow fn isHash(codepoint: U32) -> Bool = codepoint == HASH or codepoint == "#"[0]

fn codepointAccess(borrow stdout: mut PrintStream) {
    ascii = "ab#"
    mixed = "aä€😀b"
    stdout.println("ascii[0], ascii[2]: " + ascii[0].toString() + ", " + ascii[2].toString())
    stdout.println("ascii[$ - 1] is #: " + isHash(ascii[$ - 1]).toString())
    stdout.println("ascii[0] is #: " + isHash(ascii[0]).toString())
    foreach index in 0..<mixed.size {
        stdout.println("mixed[" + index.toString() + "]: " + mixed[index].toString())
    }
    stdout.println("literal: " + "ä😀"[1].toString())
}

fn fromCodepoints(borrow stdout: mut PrintStream) {
    stdout.println("fromCodepoint: " + describe(String.fromCodepoint(0x1F600)))
    codepoints: Array<U32> = [0x61, 0xE4, 0x20AC, 0x1F600]
    stdout.println("fromCodepoints: " + describe(String.fromCodepoints(codepoints)))
    stdout.println("fromCodepoints of none: " + describe(String.fromCodepoints(Array.empty::<U32>())))
    stdout.println("fromCodepoints of a String: " + describe(String.fromCodepoints("aä€😀")))
    foreach invalid in [0xD800 as U32, 0xDFFF as U32, 0x110000 as U32] {
        try {
            stdout.println("BUG: " + String.fromCodepoint(invalid))
        } catch e {
            stdout.println((if (e is InvalidCodepointException) "InvalidCodepointException: " else "BUG: ") + (e.message ?: "?"))
        }
    }
}

fn trimming(borrow stdout: mut PrintStream) {
    // U+3000 and U+A0 are encoded in 3 and 2 bytes
    foreach text in ["", " ", " \t\r\n\u{A0}\u{3000}", "a", " ä b\n", "\u{3000}\u{A0}€ 😀\u{A0}\u{3000}", "\u{200B}a"] {
        stdout.println("trimmed: " + describe(text.trim()) + " start: " + text.trimStart().size.toString() + " end: " + text.trimEnd().size.toString())
    }

    var nWhitespace = 0
    foreach codepoint in (0 as U32)..=0xFFFF {
        if isWhitespace(codepoint) {
            set nWhitespace += 1
        }
    }
    stdout.println("whitespace codepoints: " + nWhitespace.toString())

    multibyte = "aä€😀b"
    copied = multibyte[1..<4].trimmed()
    stdout.println("independent substring: " + describe(copied))
    stdout.println("independent substring sizes: " + copied.size.toString() + ", " + copied.utf8Data.size.toString())
    emptyCopy = multibyte[2..<2].trimmed()
    stdout.println("independent empty: " + describe(emptyCopy))
    stdout.println("independent empty sizes: " + emptyCopy.size.toString() + ", " + emptyCopy.utf8Data.size.toString())
}

fn splitting(borrow stdout: mut PrintStream) {
    foreach text in ["", ",", "a", "a,b", ",a,,b,", "ä,€😀,b"] {
        stdout.println("split " + text + " at ,: " + describeAll(text.splittingAt(",")))
    }
    stdout.println("split at €😀: " + describeAll("a€€😀b€😀".splittingAt("€😀")))
    stdout.println("split aaa at aa: " + describeAll("aaa".splittingAt("aa")))

    range: mut _ = "a,b".splittingAt(",")
    range.popFront()
    stdout.println("iterating a range leaves it as it is: " + describeAll(range) + " " + describeAll(range))
    range.popFront()
    range.popFront()
    stdout.println("at the end: " + describeAll(range))

    parts = "x=1;y=2".splittingAt(";").collectToList()
    stdout.println("collected: " + parts.size.toString() + ", " + parts[1])

    foreach text in ["", "\n", "a", "a\nb\n", "ä\r\n\r\n\n€", "a\rb\r"] {
        stdout.println("lines: " + describeAll(text.lines()))
    }
}

fn replacing(borrow stdout: mut PrintStream) {
    stdout.println("replace: " + describe("a-b--c".replace("-", "€")))
    stdout.println("replace with nothing: " + describe("ä-b-".replace("-", "")))
    stdout.println("replace what isn't there: " + describe("abc".replace("x", "y")))
    stdout.println("replace aa in aaa: " + describe("aaa".replace("aa", "b")))
    stdout.println("join: " + describe(["a", "", "ä"].join(", ")))
    none: Array<String> = []
    stdout.println("join none: " + describe(none.join(", ")))
}
