package emerge.std

import emerge.std.io.{PrintStream, InMemoryPrintStream}

export interface Printable {
    export fn printTo(self, borrow stream: mut PrintStream)
}

export fn printToString(self: Printable) -> own String {
    buf: own _ = InMemoryPrintStream.new()
    self.printTo(buf)
    bytes = buf.copyToByteArray()
    return String.fromUtf8(bytes)
}