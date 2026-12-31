package emerge.platform

import emerge.std.io.PrintStream

// Puts the name of a function, as the stack trace gives it (see StackTraceElement.procedureName), to [stream].
// If the backend mangled the names of emerge functions, this puts the demangled form, readable to humans.
// Other names are put as they are.
export intrinsic fn putDemangledNameTo(mangledName: String, borrow stream: mut PrintStream)
