package emerge.std.io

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
