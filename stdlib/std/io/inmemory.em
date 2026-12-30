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

    // TODO: give the bytes without copying them. Freezing them along with the stream works, but the storage of the
    // ArrayList is an Array<S8?> with room to spare; see roadmap items 22 and 29
    export fn copyToByteArray(self: read _) -> own Array<S8> = self.bytes.copyToArrayOfConst()

    export fn new() -> own InMemoryPrintStream = InMemoryPrintStream.new("\n")
    export fn new(endOfLine: String) -> own InMemoryPrintStream = InMemoryPrintStream(endOfLine)
}