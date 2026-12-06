package emerge.platform.io

import emerge.std.io.{StandardIn, StandardOut, StandardError}
import emerge.platform.{writeFully, readOnce, FD_STDIN, FD_STDOUT, FD_STDERR}

// The implementation of the standard streams in emerge.std.io. Every function takes the token: anybody can call into
// emerge.platform, and without it these functions would let whoever calls them use the streams.

export fn readFromStandardIn(borrow stream: mut StandardIn, borrow target: mut Array<S8>) -> UWord = readOnce(FD_STDIN, target)

export fn writeToStandardOut(borrow stream: mut StandardOut, data: read Array<S8>) {
    writeFully(FD_STDOUT, data)
}

export fn writeToStandardError(borrow stream: mut StandardError, data: read Array<S8>) {
    writeFully(FD_STDERR, data)
}
