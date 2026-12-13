package emerge.std.io

import emerge.std.collections.{ArrayList, copyToArrayOfConst}

export class InMemoryPrintStream : PrintStream & NonToken {
    private bytes: mut _ = ArrayList::<S8>()
    private endOfLine: String = init

    private nothrow constructor {}

    export override fn put(self: mut _, borrow str: String) {
        foreach byte in str.utf8Data {
            self.bytes.append(byte)
        }
    }
    export override fn putEndOfLine(self: mut _) {
        self.put(self.endOfLine)
    }

    export get fn length(self) -> UWord = self.bytes.size

    // TODO: return the bytes directly once it is possible to freeze the bytes member along with the stream parent object
    export fn copyToByteArray(self: const _) -> own Array<S8> = self.bytes.copyToArrayOfConst()

    export fn new() = InMemoryPrintStream.new("\n")
    export fn new(endOfLine: String) = InMemoryPrintStream(endOfLine)
}