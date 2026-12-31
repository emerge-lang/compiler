package emerge.platform

import emerge.std.io.PrintStream

// Puts the location in the source code that the code at [address] was compiled from to [stream], e.g. `main.em:17`,
// for the addresses that the stack trace gives (see StackTraceElement.address).
// If the platform module implementation can't tell, it puts the address in hex.
export intrinsic fn putSourceLocationTo(address: UWord, borrow stream: mut PrintStream)
