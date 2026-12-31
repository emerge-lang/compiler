package emerge.std.io

import emerge.platform.io.{readFromStandardIn, writeToStandardOut, writeToStandardError}

// The standard input of the process. There is one, so there is one instance of this class. Each target's platform
// module implements it in emerge.platform.io.
export unique class StandardIn : ByteSource {
    export nothrow constructor {}

    export override fn readInto(self: mut _, borrow target: mut Array<S8>) -> UWord = readFromStandardIn(self, target)
}

// The standard output of the process. There is one, so there is one instance of this class. Writes are not
// buffered.
export unique class StandardOut : PrintStream {
    export nothrow constructor {}

    export override fn put(self: mut _, str: String) {
        writeToStandardOut(self, str.utf8Data)
    }

    export override fn putEndOfLine(self: mut _) {
        writeToStandardOut(self, LINE_END.utf8Data)
    }
}

// The standard error output of the process. There is one, so there is one instance of this class. Writes are not
// buffered.
export unique class StandardError : PrintStream {
    export nothrow constructor {}

    export override fn put(self: mut _, str: String) {
        writeToStandardError(self, str.utf8Data)
    }

    export override fn putEndOfLine(self: mut _) {
        writeToStandardError(self, LINE_END.utf8Data)
    }
}

private LINE_END = "\n"
