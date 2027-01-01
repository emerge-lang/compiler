# Building emerge programs with Bazel

This page describes how to set up a build using the [bazel build tool](https://bazel.build) to build a
program written in emerge.

*Bazel is a beast in-and-of itself. If you want to understand all that is going on, prepare to dig through the
bazel documentation and sources quite a bunch. However, setting up a project by copy-🍝ing from this page is simple.*

## Getting Started

### 1. Install necessary software

Linux and Windows are supported as compiler hosts on `x86_64` and on `arm64`, and either host architecture can
build for either target architecture; see [Cross-compilation](#cross-compilation) below.

The supported Bazel version is 9.4.0 or a later Bazel 9 release. Bazel 8 and earlier are not supported.

#### On Linux

1. install the latest version of the emerge toolchain, see [the main readme](../readme.md). Take the package or
   archive for the host architecture, `amd64`/`x86_64` or `arm64`/`aarch64`; whichever you install, it can compile
   for both target architectures.
2. install bazelisk, a version management for bazel: https://github.com/bazelbuild/bazelisk

#### On Windows

All you need is bazelisk; bazel downloads the toolchain itself, picking the archive for your host architecture.
I recommend getting bazelisk through [Chocolatey](https://chocolatey.org/); so you should be ready to with these
three commands:

```powershell
win-get install chocolatey
choco upgrade chocolatey
choco install bazelisk
```

### 2. Determine your project name, location, ...

1. If you don't have one already, create some space for your emerge program to live in. For this tutorial,
   say we store our project in `~/coding/emerge-demo`. So:

   ```bash
   mkdir -p ~/coding/emerge-demo && pushd $_
   ```
2. choose an emerge package name for your project. Like in the JVM world, this should be your reverse domain name.
   So this could be e.g. `com.acme.frobnicator` or `io.github.myusername.fiddleproject`

### 3. Configure Bazel

1. Add a new file `.bazelversion` to select the supported Bazel release:
   ```
   9.4.0
   ```
2. Add a new file `.bazelrc` with the following content:
   ```
   common --registry=https://raw.githubusercontent.com/emerge-lang/bazel-registry/refs/heads/main
   common --registry=https://bcr.bazel.build
   build --platforms=//:linux_x64
   ```
3. Add a new file `MODULE.bazel` with the following content:
    ```python
    # BUILD refers to @platforms directly.
    bazel_dep(name = "platforms", version = "1.0.0")

    bazel_dep(
        name = "rules_emerge",
        version = "0.2.0",       # !!! replace with the latest version of emerge
    )
    ```
4. Add a new file `BUILD` with the following content:
   ```python
   # imports
   load("@rules_emerge//:binary.bzl", "emerge_binary")
   load("@rules_emerge//:emerge_module.bzl", "emerge_module")
   
   # this tells bazel that there is one emerge module in your project
   emerge_module(
       name = "com.acme.frobnicator",      # !!! replace with your emerge package name
       source_directory = "src"            # this is where your source files will live, relative to the BUILD file
   )
   
   # this tells bazel to compile your emerge module to an executable
   emerge_binary(
       name = "my_binary",                       # this name is only relevant for invoking bazel
       root_module = "//:com.acme.frobnicator",  # this tells bazel that your executable should contain the com.acme.frobnicator module
   )
   
   # This Bazel platform selects the Emerge target x86_64-pc-linux-gnu through its @platforms constraints.
   # It is needed because Bazel would otherwise use the OS+CPU of the host running the build.
   platform(
       name = "linux_x64",
       constraint_values = [
           "@platforms//os:linux",
           "@platforms//cpu:x86_64",
       ],
   )
   ```

   The `platform(...)` rule declares a **Bazel platform**. Its label, `//:linux_x64`, is a **Bazel build target**;
   the `@platforms` constraints select the distinct **Emerge target** `x86_64-pc-linux-gnu`. The `--platforms` option
   in `.bazelrc` selects that Bazel platform for the build.

5. Create the source directory
   ```bash
   mkdir src
   ```

Your project directory should now look like so:

```
~/coding/emerge-demo
├── .bazelrc
├── .bazelversion
├── BUILD
├── MODULE.bazel
└── src
```
   
### 4. Write some code

You can now add code in the `src/` directory. Like in Java, the directory sturcture of your source tree must
match the package structure in the emerge semantics. However, the common prefix for your project (`com.acme.frobnicator`
in the example) can be omitted. So, e.g., create `src/main.em` with this content:

```
package com.acme.frobnicator

import emerge.platform.World
import emerge.std.io.StandardOut

fn main(world: mut World) {
    out = StandardOut.take(world)!!
    out.println("Hello, World!")
}
```

### 5. Compile and run your program

You can now build your program by running

```bash
bazelisk build //:my_binary
```

It should output something like this:

```
INFO: Analyzed target //:my_binary (84 packages loaded, 385 targets configured).
INFO: From Compiling the emerge standard library for x86_64-pc-linux-gnu:
Errors: 0, Warnings: 0
...
INFO: From Compiling emerge module com.acme.frobnicator:
Errors: 0, Warnings: 0
----------
loading interfaces: 196.016ms
lexical analysis: 129.014ms
semantic analysis: 596.475ms
backend: 889.668ms
writing the interface: 3.286ms
total time: 2.688s
INFO: From Linking emerge binary bazel-out/k8-fastbuild/bin/x86_64-pc-linux-gnu/runnable:
----------
linking: 116.333ms
total time: 884.128ms
INFO: Found 1 target...
Target //:my_binary up-to-date:
  bazel-bin/x86_64-pc-linux-gnu/runnable
INFO: Elapsed time: 16.503s, Critical Path: 16.11s
INFO: 4 processes: 1 internal, 3 linux-sandbox.
INFO: Build completed successfully, 4 total actions
````

_If you get an error about a missing toolchian, double check whether you installed the emerge toolchain properly._

You can see that bazel has put your compiled program at `bazel-bin/x86_64-pc-linux-gnu/runnable`. So now we can run it,
and it should print "Hello, World!":

```bash
bazel-bin/x86_64-pc-linux-gnu/runnable
```

*Note: you can't run that on Windows natively, as it's a linux executable. You can with [WSL][WSL] just fine, though :)*

## Multiple emerge modules

If you want to split your program into multiple emerge modules, this is easily done in the bazel build. Say we want
to split out a `com.acme.frobnication` module from our program to separate logic from UI. Start by declaring a second
`emerge_module` in `BUILD`:

```python
emerge_module(
    name = "com.acme.frobnication",
    source_directory = "lib",
)
```

Then, declare a dependency from your main program to your library module:

```python
emerge_module(
    name = "com.acme.frobnicator",
    source_directory = "src",
    uses = ["//:com.acme.frobnication"],
)
```

You can now refactor your code to move the core logic into the `lib` subdirectory and keep IO/UI related code in
`src`.

A module can only access the modules listed in its own `uses`, not the ones that these use in turn.

### What gets compiled again

Bazel compiles each module on its own, and the standard library once for each Emerge target. After a change to a
module, it compiles only that one again, and links the executable. The modules that use it, directly or indirectly, are compiled
again only if something changed that they can notice: exported declarations, or the member variables of exported classes.
So splitting a program into modules makes builds faster.

## Multiple executables

All executables are called `runnable` by default. If there is more than one `emerge_binary` in a `BUILD` file, give them
different names:

```python
emerge_binary(
    name = "my_other_binary",
    root_module = "//:com.acme.frobnicator",
    executable_name = "frobnicator",       # results in bazel-bin/x86_64-pc-linux-gnu/frobnicator
)
```

## Cross-compilation

*See also: [Bazel platforms](https://bazel.build/concepts/platforms).*

For Linux, the Emerge targets are `x86_64-pc-linux-gnu` and `aarch64-unknown-linux-gnu`; the toolchain archive Bazel
downloads contains the C runtime for both. A Bazel platform selects an Emerge target through its `@platforms`
constraints. To build for an Emerge target other than your project's default:

1. remove the default Bazel platform setting from `.bazelrc`
   *(if you set up the project using this guide, your .bazelrc contains a fixed `--platforms=` setting)*
1. declare the Bazel platform in your `BUILD` file
   ```python
   # This Bazel platform selects the Emerge target aarch64-unknown-linux-gnu.
   platform(
       name = "linux_arm64",
       constraint_values = [
           "@platforms//os:linux",
           "@platforms//cpu:arm64",
       ]
   )
   ```
2. invoke Bazel with the different Bazel platform:
   ```bash
   bazelisk build //:my_binary --platforms=//:linux_arm64
   ```

   Here, `//:my_binary` is the Bazel build target and `//:linux_arm64` labels the Bazel platform; that Bazel
   platform's constraints select the Emerge target `aarch64-unknown-linux-gnu`.

### Android

For Android on `arm64`, declare a Bazel platform with `@platforms//os:android` and `@platforms//cpu:arm64`; these
constraints select the Emerge target `aarch64-linux-android`. This needs the Android NDK, which Bazel doesn't download
for you: install it, and set the environment variable `ANDROID_NDK_HOME` to its directory, e.g.
`~/Android/Sdk/ndk/28.2.13676358`. See [here](toolchain-without-bazel.md#android) for how to run the executable, which
Android versions it runs on and what to mind when you publish it.

## Accessing the C FFI

**Use with extreme caution! The C FFI is not stable, let alone safe to use. It was never intended to be
used outside of `emerge.platform`.**  
**The C FFI may not be accessible in future releases!**

To access the C FFI, you need to declare a dependency on the `emerge.ffi.c` module; otherwise, the emerge compiler
will not allow you to access the C FFI specific data-types and functions:

```
(ERROR) Module com.acme.frobnicator cannot access class CPointer because it doesn't declare a dependency on module emerge.ffi.c. Declare that dependency (this should be done by your build tool, really).

in .../src/main.em:
  |
7 |      println("Hello, World!")
8 |      x: CPointer<S32>? = null
  |     ☝️
9 |  }
  |
```

`emerge.ffi.c` is a module supplied by the toolchain, not by the library ecosystem. To refer to these "built-in" modules,
use the `@rules_emerge//builtin_module` bazel-package. In your `BUILD` file:

```python
emerge_module(
    name = "com.acme.frobnication",
    source_directory = "lib",
    uses = [
        "@rules_emerge//builtin_module:emerge.ffi.c",
    ],
)
```

[WSL]: https://learn.microsoft.com/en-us/windows/wsl/install