package emerge.std.coresupport

import emerge.core.unwind.StackTraceElement
import emerge.std.io.PrintStream
import emerge.platform.StackTraceCollector
import emerge.platform.putDemangledNameTo
import emerge.platform.putSourceLocationTo
import emerge.core.reflection.type

// takes the collector because it prints the stack trace, see Throwable.getStackTrace
export fn printTo(self: Throwable, borrow target: mut PrintStream, borrow collector: read StackTraceCollector) {
    target.put(self.type.baseType.canonicalName)
    target.put(": ")
    target.put(self.message ?: "<no message>")
    target.putEndOfLine()

    stackTrace = self.getStackTrace(collector)
    if isNull(stackTrace) {
        target.put("  ! stack trace not set")
        return
    }
    foreach element in stackTrace!! {
        target.put("  at ")
        element.printTo(target)
        target.putEndOfLine()
    }
}

export fn printTo(self: StackTraceElement, borrow target: mut PrintStream) {
    putDemangledNameTo(self.procedureName, target)
    target.put(" (")
    putSourceLocationTo(self.address, target)
    target.put(")")
}