package bytesources

import emerge.core.utf8.InvalidUtf8Exception
import emerge.platform.World
import emerge.std.io.{ByteSource, PrintStream, StandardIn, StandardOut, readBytes, readText, readLines}

// gives [data] in pieces of at most [pieceSize] bytes, like a pipe or a socket can
class PiecewiseSource : ByteSource {
    private data: const Array<S8> = init
    private pieceSize: UWord = init
    private var position: UWord = 0

    override fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord {
        nBytes = (self.data.size - self.position).coerceAtMost(self.pieceSize).coerceAtMost(target.size)
        Array.copy(self.data, self.position, target, 0, nBytes)
        set self.position = self.position + nBytes
        return nBytes
    }
}

fn source(text: String, pieceSize: UWord) -> own PiecewiseSource = PiecewiseSource(text.utf8Data, pieceSize)

fn printLines(borrow log: mut PrintStream, title: String, text: String) {
    log.println(title)
    src: mut _ = source(text, 3)
    foreach line in src.readLines() {
        log.println("  [" + line + "]")
    }
}

fn printFailure(borrow log: mut PrintStream, title: String, e: Throwable) {
    if e is InvalidUtf8Exception {
        log.println(title + ": InvalidUtf8Exception")
    } else {
        log.println("BUG: unexpected " + (e.message ?: "throwable"))
    }
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // the pieces end within the codepoints
    text: mut _ = source("grüße, 世界\n", 2)
    stdout.println("text: " + text.readText())
    stdout.println("at the end: [" + text.readText() + "]")

    partlyRead: mut _ = source("skipped, read", 100)
    partlyRead.readInto(Array.new::<S8>(9, 0 as S8))
    stdout.println("the rest: " + partlyRead.readText())

    // more than the initial buffer, and exactly as much
    large: mut _ = PiecewiseSource(Array.new::<S8>(10000, 120 as S8), 999)
    stdout.println("large: " + large.readText().size.toString())
    full: mut _ = PiecewiseSource(Array.new::<S8>(4096, 120 as S8), 4096)
    stdout.println("as large as the buffer: " + full.readBytes().size.toString())

    printLines(stdout, "nothing:", "")
    printLines(stdout, "one end:", "\n")
    printLines(stdout, "no end at the end:", "a\nb")
    printLines(stdout, "end at the end:", "a\nb\n")
    printLines(stdout, "empty lines and CRLF:", "a\r\n\r\n\nü\r\n")
    printLines(stdout, "CR without LF:", "a\rb\r")

    invalid: Array<S8> = [97, 10, -1]
    try {
        src: mut _ = PiecewiseSource(invalid, 10)
        src.readText()
        stdout.println("BUG: read text that isn't UTF-8")
    } catch e {
        printFailure(stdout, "readText", e)
    }
    try {
        src: mut _ = PiecewiseSource(invalid, 10)
        src.readLines()
        stdout.println("BUG: read lines that aren't UTF-8")
    } catch e {
        printFailure(stdout, "readLines", e)
    }

    // a source that is a token; the tests run with an empty standard input
    stdin = StandardIn.take(world)!!
    stdout.println("standard input: [" + stdin.readText() + "]")
}
