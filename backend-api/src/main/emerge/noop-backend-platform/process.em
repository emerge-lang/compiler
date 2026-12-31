package emerge.platform

import emerge.std.process.ProcessEnvironment

export intrinsic fn getEnvironmentVariable(borrow environment: read ProcessEnvironment, borrow name: read OsString) -> own OsString?

export intrinsic fn setEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString, borrow value: read OsString)

export intrinsic fn removeEnvironmentVariable(borrow environment: mut ProcessEnvironment, borrow name: read OsString)

export intrinsic fn snapshotEnvironment(borrow environment: read ProcessEnvironment) -> own Array<OsString>
