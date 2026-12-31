# How to invoke the emerge toolchain without bazel

This is relevant for you if you don't want to or can't use bazel to build your emerge project.

After you have the toolchain installed, you need to collect the constituents of the compiler invocation
1. the JRE executable. After installation, there is a convenient symlink in the directory of the toolchain,
   so you can confidently hard-code the JRE executable to be this:
   `/opt/emerge-toolchain/$VERSION/jre/bin/java`
2. the JAR file that contains the actual toolchain and compiler code. This can always be found here:
   `/opt/emerge-toolchain/$VERSION/bin/toolchain.jar`
3. the `toolchain-config.yml` whose `targets:` section contains the target configurations: host-specific resources
   for using each target. This is also installed and set up automatically, so you can also hardcode this one:
   `/opt/emerge-toolchain/$VERSION/toolchain-config.yml`
4. **An `emerge-project.yml` for the codebase you want to compile**, see [below](#the-project-file)

So an example invocation of the compiler would look like so:

```bash
/opt/emerge-toolchain/0.1.0/jre/bin/java \
   -jar /opt/emerge-toolchain/0.1.0/bin/toolchain.jar \
   --toolchain-config /opt/emerge-toolchain/0.1.0/toolchain-config.yml \
   compile-project
```

This compiles all modules of the project in the current directory, and links its executables. These arguments are optional:

* `--project <file>`: the project file, if it isn't `emerge-project.yml` in the current directory
* `--target <target>`: the target to compile for, see [Targets](#targets). Defaults to the target matching the host's
  OS and architecture. There is no native target for Windows, so `--target` must always be given there.
* `--profile <profile>`: see [Profiles](#profiles). Defaults to `debug`.
* `--executable <name>`: build only this executable, and the modules in it. Can be given multiple times.

## The project file

```yaml
build-directory: build

modules:
  com.acme.app:
    sources: src
    uses: [com.acme.lib, emerge.ffi.c]
  com.acme.lib:
    sources: ../acme-lib/src
    assume-changed: false

executables:
  app:
    module: com.acme.app

profiles:
  tiny:
    extends: release
    whole-program: true
```

All paths are relative to the project file. It doesn't mention any target, so every project can be compiled for all of them.

* `build-directory`: where to put everything. The executable from above ends up in `build/x86_64-pc-linux-gnu/debug/app`.
  Each target and profile has a directory of its own, so switching between them doesn't discard anything.
* `modules`: all modules that are not part of the toolchain, by their name
    * `sources`: the directory with the source code
    * `uses`: the modules that the code can access. The standard library and `emerge.platform` don't have to be declared,
      but `emerge.ffi.c` does.
    * `assume-changed`, defaults to `true`: whether to compile the module every time. With `false`, the results of an
      earlier build are reused if there are any, **without looking at the sources**. This is meant for libraries, so that
      only your own code gets compiled again. After changing or updating such a library, delete the build directory. The
      module is still compiled again if a module that it uses is, or after an update of the compiler.
* `executables`, optional: the programs to build, by the name of the file
    * `module`: the module whose `main` function starts the program. This one and all that it uses make up the program.
      Several modules can have a `main` function; this is the one that counts.
    * `position-independent-executable`: see [Target options](#target-options)
* `profiles`, optional: see below

### Profiles

A profile is a set of options. `debug` and `release` always exist, and can be changed in the project file:

| Option            | `debug` | `release` | Meaning                                                                          |
|-------------------|---------|-----------|----------------------------------------------------------------------------------|
| `emit-debug-info` | `true`  | `false`   | see [Target options](#target-options)                                                          |
| `whole-program`   | `false` | `false`   | compile each executable at once from the source code of all its modules, including the standard library. Nothing is reused then |

`extends` names the profile that the other options are taken from; without it, that is `debug`.

After changing the options of a profile, delete its directory. Otherwise, the standard library and modules with
`assume-changed: false` keep the old options.

## Compiling modules separately

`compile-module` and `link` are for build tools. They don't use a project file: everything that the result depends on is in
the arguments. The program from above is built like this:

```bash
TOOLCHAIN="/opt/emerge-toolchain/0.1.0/jre/bin/java -jar /opt/emerge-toolchain/0.1.0/bin/toolchain.jar --toolchain-config /opt/emerge-toolchain/0.1.0/toolchain-config.yml"

# the standard library and the target-specific modules; they are always compiled together
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build --builtins

# once for each module
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build \
   --module com.acme.lib --sources ../acme-lib/src \
   --dependency build/builtins.emi
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build \
   --module com.acme.app --sources ./src \
   --uses com.acme.lib --uses emerge.ffi.c \
   --dependency build/builtins.emi --dependency build/com.acme.lib.emi

# builds the executable
$TOOLCHAIN link --target x86_64-pc-linux-gnu --output-directory build --executable-name app \
   --module build/builtins.emi --module build/com.acme.lib.emi --module build/com.acme.app.emi \
   --entrypoint-module com.acme.app
```

* `--uses` names a module that the source code can access, like `uses` in the project file
* `--dependency` is the `.emi` file of a module that is needed to compile this one: the builtins, all modules in `--uses`,
  and all modules that these use in turn
* `--module` of `link` is the `.emi` file of a module of the program. All of them are needed, including the builtins. The
  `.o` file has to be in the same directory.
* `--entrypoint-module` names the module whose `main` function starts the program. Several modules can have one; without
  this argument, exactly one of the modules has to.
* `--target-option` sets one of the [target options](#target-options), e.g.
  `--target-option emit-debug-info=true`. Both commands have it, and it can be given multiple times.

The path given with `--sources` ends up in the results, e.g. in debug info. If it is relative, the results are the same on
all machines, and can be shared between them.

`compile-module` puts these files into the output directory. For the builtins, they are called `builtins` instead of
`<module>`:

| File                   | Content                                                                                     |
|------------------------|---------------------------------------------------------------------------------------------|
| `<module>.o`           | the machine code, for `link`                                                                |
| `<module>.emi`         | the interface: all that the compiler needs to know to compile the modules that use this one |
| `<module>.emi-src`     | for error messages: where the declarations are, and which names are not exported. It is optional, and is looked for next to the `.emi` file |
| `<module>.ll`, `.bc`   | intermediate results, not needed by any other command                                       |

A module can only be compiled after `--builtins` and all the modules it uses. Modules that don't use each other can be
compiled at the same time. The sources of the used modules are not needed, only their interfaces.

The toolchain does not find out what has to be compiled again, that is up to the caller:

* after a change to a module: that module. If that changes the content of its `.emi` file, also all modules that use it, be
  it directly or through other modules. The `.emi` file stays the same e.g. when only the bodies of functions change, or
  declarations that are not exported; except for member variables, which it always contains.
* after an update of the toolchain, or a change to `emit-debug-info`: everything, including `--builtins`

`link` has to be done again after any of that.

The `.emi-src` file of a used module changes more often than the `.emi` file, but matters only if a diagnostic refers to
that module. To find out, use `--unused-inputs-list <file>`: `compile-module` writes the paths of the `.emi-src` files to
that file that had no influence on the results, one per line. As long as nothing else changes, changes to these can be
ignored. This is made for `unused_inputs_list` of bazel.

The compiler rejects `.emi` files from a different version of the compiler, which is the git commit it was built from. If
it was built with uncommitted changes, each build counts as a different version.

## In Termux

The archive for Termux has a script that takes care of 1. to 3.; only the project file is left to you:

```bash
$PREFIX/opt/emerge-toolchain/$VERSION/bin/emerge-toolchain compile-project
```

All the [targets](#targets) are available; `aarch64-linux-android` is the default there. It needs no NDK: the startup code comes from the package
`ndk-sysroot`, and the C library from the device. Set `ANDROID_NDK_HOME` to use an NDK anyway. The executables run right
in Termux, as long as they are in its home directory and not on the shared storage. Those for the linux targets don't;
copy them to a linux machine.

LLVM comes from the packages of Termux as well, which only offers the latest version. If the compiler stops working after
an update of `llvm`, please report it.

## Target options

`emit-debug-info` belongs into a profile, and `position-independent-executable` to an executable in the project file. For
`compile-module` and `link`, give them with `--target-option`.

* `emit-debug-info`, defaults to `false` for `--target-option`: whether the executable contains debugging symbols (variable names and types).
  Line numbers and function names are always included. Only has an effect when compiling, not when linking.
* `position-independent-executable`, defaults to `true`: whether to build a position independent executable (PIE). The
  OS loads these at a different address each time (address space layout randomization). Set it to `false` for an
  executable that is always loaded at the same address. Android only runs PIEs, so that target rejects `false`. Only has
  an effect when linking.

## Targets

The compiler has a backend for each of these targets: `x86_64-pc-linux-gnu`, `aarch64-unknown-linux-gnu` and
`aarch64-linux-android` (see [Android](#android)). Select a target by name with `--target` on the command line.

The distributable archives for Linux, Windows and Termux carry the C runtime for both Linux targets, so the installed
`toolchain-config.yml` has a target configuration for each of those targets. No further setup is needed for them on
any of these hosts.

For the Linux targets, a compiler built from this repository is different: `toolchain-config.yml.dist` configures
`x86_64-pc-linux-gnu` alone and has the target configuration for `aarch64-unknown-linux-gnu` commented out, because
the aarch64 `Scrt1.o`, `crtbeginS.o`, `crtendS.o`, `libc.so`, `ld.so` and `libunwind-aarch64.a` are not in the
repository. Take them from a distributable archive, from a cross toolchain (`gcc-aarch64-linux-gnu` and a libunwind
configured with `--host=aarch64-linux-gnu`), or from an aarch64 machine, and uncomment the section.

Every target configuration in `toolchain-config.yml` is read when the toolchain starts, and all paths in the file have
to exist by then, whichever target is being compiled.

### Android

`aarch64-linux-android` builds command line executables for 64-bit ARM devices with Android 11 (API level 30) or
newer. They link against the C library of Android, so they don't run on other linux systems, and executables for
`aarch64-unknown-linux-gnu` don't run on Android.

The distributable archives don't carry the C runtime for this target. Unless you compile [in Termux](#in-termux), it
comes from the Android NDK, which you have to install yourself (tested with r28c). Set `ndk-directory` in the
`aarch64-linux-android` section under `targets:` in `toolchain-config.yml`, or the environment variable
`ANDROID_NDK_HOME`, to the directory of the NDK version, e.g. `~/Android/Sdk/ndk/28.2.13676358`. The other targets work
without it.

To run an executable on a device:

```bash
adb push runnable /data/local/tmp/
adb shell "chmod +x /data/local/tmp/runnable && /data/local/tmp/runnable"
```

Mind the licenses when you publish an executable: it contains startup code from the NDK, which is under the BSD 2-clause
license and the Apache License 2.0. That goes for executables compiled in Termux, too. The notices are in
`toolchains/llvm/prebuilt/<host>/sysroot/NOTICE` in the NDK.
