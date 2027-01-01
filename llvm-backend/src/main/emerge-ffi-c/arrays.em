package emerge.ffi.c

export intrinsic nothrow fn addressOfFirst(self: read Array<out read Any?>) -> COpaquePointer

// Reads the pointer at [index] from a C array of pointers, such as argv. The pointed-to memory is not copied.
export intrinsic nothrow fn cPointerAt(pointers: COpaquePointer, index: UWord) -> COpaquePointer

