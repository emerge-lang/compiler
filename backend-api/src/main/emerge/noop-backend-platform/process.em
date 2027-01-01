package emerge.platform

import emerge.std.process.ProcessEnvironment

export intrinsic fn getEnvironmentVariable(borrow environment: read ProcessEnvironment, borrow name: read OsString) -> own OsString?

export intrinsic fn setEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString, borrow value: read OsString)

export intrinsic fn removeEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString)

// Returns alternating names and values. Malformed entries are skipped and the first occurrence of a name wins,
// matching getenv lookup. Everything is copied: later libc calls cannot invalidate this snapshot.
export intrinsic fn snapshotEnvironment(borrow environment: read ProcessEnvironment) -> own Array<OsString>
