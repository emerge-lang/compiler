package emerge.platform.io

import emerge.std.io.{StandardIn, StandardOut, StandardError}

// The implementation of the standard streams in emerge.std.io. Every function takes the token: anybody can call into
// emerge.platform, and without it these functions would let whoever calls them use the streams.

export intrinsic fn readFromStandardIn(borrow stream: mut StandardIn, borrow target: mut Array<S8>) -> UWord

export intrinsic fn writeToStandardOut(borrow stream: mut StandardOut, data: read Array<S8>)

export intrinsic fn writeToStandardError(borrow stream: mut StandardError, data: read Array<S8>)
