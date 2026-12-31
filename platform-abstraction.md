# Hosts, targets, and the platform module

| Term | Meaning |
|------|---------|
| **Host** | The machine/environment running the compiler. |
| **Target** | The CPU, OS, and ABI/environment the output runs on, identified by an Emerge target name such as `x86_64-pc-linux-gnu` or `aarch64-linux-android`. |
| **Backend** | The compiler component that generates and links code for one target. `--target` selects the target, not the backend directly. |
| **Target configuration** | Host-specific resources for using a target, configured under `targets:` in `toolchain-config.yml`. |
| **Target options** | Per-invocation settings, such as those passed with `--target-option`. |
| **Platform module** | Specifically `emerge.platform`, which provides target-specific primitives to the standard library. |
| **Toolchain** | The compiler distribution, including its backends, host tools, target configurations, and resources for compiling and linking. |

Emerge as a language (that is: syntax, semantics and standard library) should be independent of the host and target.
Practical limitations will certainly limit the variety of supported targets, but it should be possible to add more
without touching the language core. Each compilation selects one target.

Thus,
* The standard library may not depend on target-specific APIs outside `emerge.platform`. Memory allocation is a
  slight exception, but that is abstracted away by the compiler so while the stdlib does technically interact with
  the OS here, the exact way of doing it is not baked into the language or the stdlib implementation.
* The platform module `emerge.platform` contains the target-specific API and is always supplied by the backend
  for the selected target. For targets using the Linux implementation, the backend also supplies the `emerge.ffi.c`
  and `emerge.linux.libc` modules, and `emerge.platform` is implemented on top of them. The stdlib can import from
  `emerge.platform` to implement OS or hardware-specific functionality. `emerge.platform` should focus on providing
  primitives that are as small as possible so that the standard library sources remain descriptive and informative.
  This should also make it far easier to add new targets, as the implementation scope is smaller.

## Platform module API

The compiler is not explicitly aware of most of the API that the target-specific implementation of the platform module
exposes to the other code it compiles. The exceptions are the handful of elements that the backend needs for itself,
which it references by canonical name: `emerge.platform.World` (the root token, the one instance of which is passed to
`main`), `emerge.platform.StackTraceCollector` and `collectStackTrace`, the box types (`S8Box` through `UWordBox`,
`BoolBox`, ...) and `printStackTraceToStandardError`; a few of those live outside `emerge.platform`, in `emerge.core`
and `emerge.std`. The rest of the API is documented by
[the non-functional stub implementations found in the `backend-api` module](backend-api/src/main/emerge/noop-backend-platform),
which the noop backend uses.
