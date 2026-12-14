package emerge.ffi.c

// an address, and as such no token: what it takes to read or write the memory there is another matter
export class COpaquePointer : NonToken {
    ref private pointed: Any = init
}

export class CPointer<T> {
    ref export pointed: T = init
}