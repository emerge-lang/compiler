# Emerge Lang

Emerge wants to be a programming language that gets out of your way, so you can freely experiment with your
thoughts and challenges, until the solution _emerges_ eventually.  

```
// obligatory Hello World in emerge
 
package compilerdemo

import emerge.platform.World
import emerge.std.io.StandardOut

fn main(world: mut World) {
   out = StandardOut.take(world)!!
   out.println("Hello, World!")
}
```

Key features:

* mutability is a core part of the type system (like D)
* automatic memory management (reference counting, no GC)
* enables both functional and OOP style code; as well as combining the two
* actor-style concurrency 
* statically typed, with lots of type-inference to keep your code clean and eloquent
* compiled ahead of time to native machine code using LLVM

This is **a toy language** with the main purpose of entertainment and education.
Feedback, ideas, discussions, exchanges, ... is all very welcome 🙂

## Supported Targets and Hosts

| Emerge target | OS | CPU architecture |
|---------------|----|------------------|
| `x86_64-pc-linux-gnu` | Linux | `x86_64` / `amd64` |
| `aarch64-unknown-linux-gnu` | Linux | `aarch64` / `arm64` |
| `aarch64-linux-android` | Android | `aarch64` / `arm64` |

| Compiler host | CPU architecture | Native target (the default) |
|---------------|------------------|-----------------------------|
| Linux | `x86_64` / `amd64` | `x86_64-pc-linux-gnu` |
| Linux | `aarch64` / `arm64` | `aarch64-unknown-linux-gnu` |
| Android (Termux) | `aarch64` / `arm64` | `aarch64-linux-android` |
| Windows | `x86_64` / `amd64` | None; `--target` is required |
| Windows | `aarch64` / `arm64` | None; `--target` is required |

Emerge is compiled to native code through LLVM. With the required target configurations and resources, the compiler
can cross-compile for all supported targets on all supported hosts. Windows has no native Emerge target, so
`--target` is required there.

Supporting a new compiler host is mostly a case of extending the CI to compile LLVM for that host. Supporting a new
target is more involved.

## Installation

### Debian-based linux

Download the latest `.deb` package from the [releases page][1].
Install using

```bash
sudo apt install -f ~/Downloads/emerge-toolchain-{INSERT VERSION}.deb
```

### Other linux distros

Install the dependencies manually:

* a Java runtime >= 25

Download the latest `.tar.gz` package from the [releases page][1]. Then run **after filling in**:

```sh
VERSION="<INSERT VERSION, e.g. 1.4.2>"
sudo mkdir -p "/opt/emerge-toolchain/$VERSION"
sudo tar -xp --directory=/opt/emerge-toolchain/$VERSION -f "emerge-toolchain-$VERSION.tar.gz" 
sudo /opt/emerge-toolchain/$VERSION/configure.sh
```

### Termux (Android)

On 64-bit ARM devices with Android 11 or newer, the compiler runs in [Termux](https://termux.dev).
Download the `emerge-toolchain-termux-aarch64-*.tar.gz` package from the [releases page][1].
Then run **after filling in**:

```sh
VERSION="<INSERT VERSION, e.g. 1.4.2>"
pkg install openjdk-25 llvm lld ndk-sysroot
mkdir -p "$PREFIX/opt/emerge-toolchain/$VERSION"
tar -xz -C "$PREFIX/opt/emerge-toolchain/$VERSION" -f "emerge-toolchain-termux-aarch64-$VERSION.tar.gz"
```

### Windows

Nothing to do 🎉; the build tool bazel will handle downloading and managing compiler installations for you.

### Updating

Upgrading works the same way. Each compiler release gets its own package, so you can run multiple versions
in parallel (reproducible builds ❤️).

## Running the compiler

The officially supported build tool for emerge is [bazel](https://bazel.build). See [docs/bazel.md](docs/bazel.md)
for how to set up a bazel-build for emerge (it's really simple).

Bazel is not available in Termux unfortunately; see [how to run the compiler in Termux](docs/toolchain-without-bazel.md#in-termux).

[1]: https://github.com/emerge-lang/compiler/releases
