package emerge.core.hash

export interface HashState<R> {
    export fn addRaw(self: mut _, borrow v: UWord)
    export fn addRawNull(self: mut _)
    export get fn hashValue(self) -> R
}
