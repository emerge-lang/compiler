package strings

import emerge.std.io.StandardOut
import emerge.platform.World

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
}
