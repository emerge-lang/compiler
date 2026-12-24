package emerge.std.io

import emerge.std.collections.{List, ArrayList}

// Something bytes can be read from. Whether an implementation is a token is up to it: a file is one, an array in
// memory is not.
export interface ByteSource {
    // reads at most target.size bytes into the start of [target]
    // @return how many bytes were read; 0 only at the end of the source, or if [target] is empty
    export fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord
}

// Something bytes can be written to. Whether an implementation is a token is up to it, see [ByteSource].
export interface ByteSink {
    // writes all of [data]
    export fn write(self: mut _, data: read Array<S8>)

    // passes on what this sink holds back, if anything, to where it writes to
    export fn flush(self: mut _)
}

// a PrintStream that writes the UTF-8 encoding of the text to a ByteSink. It is a token exactly when the sink is one.
export class Utf8PrintStream<S : mut ByteSink> : PrintStream {
    private sink: S = init

    export override fn put(self: mut _, str: String) {
        self.sink.write(str.utf8Data)
    }

    export override fn putEndOfLine(self: mut _) {
        self.sink.write(NEWLINE.utf8Data)
    }

    export fn flush(self: mut _) {
        self.sink.flush()
    }
}

private NEWLINE = "\n"

// reads [self] to its end
// @return all the bytes that were left to read
export fn readBytes(self: mut ByteSource) -> own Array<S8> {
    var buffer: mut Array<S8> = Array.new::<S8>(4096, 0 as S8)
    var length: UWord = 0
    while true {
        if length == buffer.size {
            bigger: own _ = Array.new::<S8>(buffer.size * 2, 0 as S8)
            Array.copy(buffer, 0, bigger, 0, length)
            set buffer = bigger
        }
        nRead = self.readInto(buffer[length..<$])
        if nRead == 0 {
            break
        }
        set length = length + nRead
    }

    result: own _ = Array.new::<S8>(length, 0 as S8)
    Array.copy(buffer, 0, result, 0, length)
    return result
}

// reads [self] to its end
// @return the text that was left to read
// @throws InvalidUtf8Exception if it isn't valid UTF-8
export fn readText(self: mut ByteSource) -> String = String.fromUtf8(self.readBytes())

// reads [self] to its end
// @return the lines that were left to read, without their ends ("\n" or "\r\n"). A line end at the end of the source
// ends the last line and doesn't start another one.
// @throws InvalidUtf8Exception if one isn't valid UTF-8
export fn readLines(self: mut ByteSource) -> own List<String> {
    bytes: const _ = self.readBytes()
    lines: own _ = ArrayList::<String>()
    var lineStart: UWord = 0
    var index: UWord = 0
    while index < bytes.size {
        if bytes[index] == LINE_FEED {
            var lineEnd = index
            if lineEnd > lineStart and bytes[lineEnd - 1] == CARRIAGE_RETURN {
                set lineEnd = lineEnd - 1
            }
            lines.append(String.fromUtf8(bytes[lineStart..<lineEnd]))
            set lineStart = index + 1
        }
        set index = index + 1
    }
    if lineStart < bytes.size {
        lines.append(String.fromUtf8(bytes[lineStart..<$]))
    }

    return lines
}

private LINE_FEED: S8 = 10
private CARRIAGE_RETURN: S8 = 13
