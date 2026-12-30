# FFI to C

Interaction with the OS on linux is done by utilizing the libc on the host system, plus libunwind
for stack traces. This is a bit "unpure", but it saves a huge amount of work
and enables Emerge to be a somewhat useful language much quicker.
To be able to utilize libc, Emerge needs a FFI for C. Additionally, it might
be desirable to utilize other C libraries to do cool projects with Emerge,
so a C FFI is a great thing to have.

Though, as the only practical use of this interface right now is to enable the use of
libc and libunwind, and only those parts of them that are needed to support the platform
abstractions for the Emerge standard library, this FFI is only extended
and fleshed out to the point where it can fulfill this purpose.  
Also, it is __not__ the goal of this FFI to allow all logic to be expressed
in Emerge that could be expressed in C. The consequence would be a
bursting-dam like abstraction leak of unsafe footguns into Emerge. Nah.

---

## Types

Emerge treats every value like it lives on the heap and is being referenced. Pass-by-value
is seen as an optimization done behind the compiler abstractions in Emerge. In C, this distinction
is essential. The FFI types live in the `emerge.ffi.c` package, which, like `emerge.platform`,
is supplied by the backend for the target platform:

* `void*` is `COpaquePointer`
* `T*` is `CPointer<T>`
* a NUL-terminated string to pass to C is a `CString`

| C type    | Emerge type                                 |
|-----------|---------------------------------------------|
| `void`    | *n/a*, `Unit` when returned from a function |
| `void*`   | `COpaquePointer`                            |
| `size_t`  | `UWord`                                     |
| `ssize_t` | `SWord`                                     |
| `char`    | `S8`                                        |
| `int`     | `S32`                                       |

## Pass-by-value vs pass-by-reference

The emerge integral types are always passed by value. To pass by reference, use `CPointer`.
Every class value is a reference, so an emerge class type maps to a pointer in C; passing a class
by value is not supported. The LLVM representation of an emerge class starts with a hidden header
(reference count, typeinfo, weak references) before the declared member fields, so it does not match
a C struct of the class's declared members.

`CPointer` and `COpaquePointer` never actually manifest in memory: they compile to a bare pointer,
and their point is to turn off emerge's reference counting for the pointed-to value.

## Declaring C functions

Like in rust and D, functions using the C calling convention can be declared in Emerge and then linked
to an actual implementation statically or dynamically by the linker:

    external(C) nothrow fn getpid() -> S32

There are special types to use for arguments and return types that allow to denote C-specific concepts like
raw pointers. Using this notation you can basically write the equivalent of a C header file and invoke these
functions from Emerge code. The compiler enforces:

* the calling convention must be `C`
* external functions must be declared `nothrow`
* only top-level functions can be external
* an optional C symbol name can be given, e.g. `external(C, "__errno_location") nothrow fn errnoLocation() -> CPointer<S32>`
  binds to the symbol `__errno_location` instead of `errnoLocation`

The backend compiles such a declaration to a plain declaration of the C symbol, and the linker resolves it.
