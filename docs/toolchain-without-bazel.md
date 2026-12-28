# How to invoke the emerge toolchain without bazel

This is relevant for you if you don't want to or can't use bazel to build your emerge project.

After you have the toolchain installed, you need to collect the constituents of the compiler invocation
1. the JRE executable. After installation, there is a convenient symlink in the directory of the toolchain,
   so you can confidently hard-code the JRE executable to be this:
   `/opt/emerge-toolchain/$VERSION/jre/bin/java`
2. the JAR file that contains the actual toolchain and compiler code. This can always be found here:
   `/opt/emerge-toolchain/$VERSION/bin/toolchain.jar`
3. the `toolchain-config.yml` that tells the compiler where its static resources are. This is also installed
   and set up automatically, so you can also hardcode this one:
   `/opt/emerge-toolchain/$VERSION/toolchain-config.yml`
4. **A `project-config.yml` for the codebase you want to compile.** This tells the compiler all it needs to know
   about the specific build it has to carry out. An example:
   ```yaml
   modules:
     - name: compilertest
       sources: ./src
       uses:
         - emerge.ffi.c
   targets:
     x86_64-pc-linux-gnu:
       output-directory: ../emerge-out
   ```
   This tells the compiler that:
    * your project consists of one emerge module, called `compilertest`
        * with its sources located at `./src` (paths are always relative to the yml file)
        * this module depends on the `emerge.ffi.c` module, enabling your code to use the C FFI
    * you want to build the `x86_64-pc-linux-gnu` target. The output should be put into `../emerge-out`

So an example invocation of the compiler would look like so:

```bash
/opt/emerge-toolchain/0.1.0/jre/bin/java \
   -jar /opt/emerge-toolchain/0.1.0/bin/toolchain.jar \
   --toolchain-config /opt/emerge-toolchain/0.1.0/toolchain-config.yml \
   project --project-config ./emerge-test-project/project-config.yml \
   compile --target x86_64-pc-linux-gnu
```

**!! Keep in mind that this is intended for computer consumption. Humans should always get a much nicer UX from a build tool.**

The executable is called `runnable`. These optional arguments of `compile` change where the results go:
* `--output-directory` takes precedence over the one in the project config, which can then omit it
* `--executable-name`

### Compiling modules separately

`compile` always compiles the entire program, including the standard library. To compile only what has changed, use
`compile-module` and `link` in place of it. They are made for build tools: they don't use a project config, so everything
the result depends on is in the arguments. The program from above, with an additional module `com.acme.lib`, is built like
this:

```bash
TOOLCHAIN="/opt/emerge-toolchain/0.1.0/jre/bin/java -jar /opt/emerge-toolchain/0.1.0/bin/toolchain.jar --toolchain-config /opt/emerge-toolchain/0.1.0/toolchain-config.yml"

# the standard library and the platform modules; they are always compiled together
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build --builtins

# once for each module
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build \
   --module com.acme.lib --sources ./lib \
   --dependency build/builtins.emi
$TOOLCHAIN compile-module --target x86_64-pc-linux-gnu --output-directory build \
   --module compilertest --sources ./src \
   --uses com.acme.lib --uses emerge.ffi.c \
   --dependency build/builtins.emi --dependency build/com.acme.lib.emi

# builds the executable
$TOOLCHAIN link --target x86_64-pc-linux-gnu --output-directory build --executable-name compilertest \
   --module build/builtins.emi --module build/com.acme.lib.emi --module build/compilertest.emi
```

* `--uses` names a module that the source code can access, like `uses` in the project config
* `--dependency` is the `.emi` file of a module that is needed to compile this one: the builtins, all modules in `--uses`,
  and all modules that these use in turn
* `--module` of `link` is the `.emi` file of a module of the program. All of them are needed, including the builtins. The
  `.o` file has to be in the same directory.
* `--target-option` sets one of the [options of the target](#options-of-a-target), e.g.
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

### In Termux

The archive for Termux has a script that takes care of 1. to 3.; only the project config is left to you:

```bash
$PREFIX/opt/emerge-toolchain/$VERSION/bin/emerge-toolchain \
   project --project-config ./emerge-test-project/project-config.yml \
   compile --target aarch64-linux-android
```

All the [targets](#targets) are available. `aarch64-linux-android` needs no NDK: the startup code comes from the package
`ndk-sysroot`, and the C library from the device. Set `ANDROID_NDK_HOME` to use an NDK anyway. The executables run right
in Termux, as long as they are in its home directory and not on the shared storage. Those for the linux targets don't;
copy them to a linux machine.

LLVM comes from the packages of Termux as well, which only offers the latest version. If the compiler stops working after
an update of `llvm`, please report it.

## Options of a target

These go next to `output-directory` in the project config, or into `--target-option` for `compile-module` and `link`:

* `emit-debug-info`, defaults to `false`: whether the executable contains debugging symbols (variable names and types).
  Line numbers and function names are always included. Only has an effect when compiling, not when linking.
* `position-independent-executable`, defaults to `true`: whether to build a position independent executable (PIE). The
  OS loads these at a different address each time (address space layout randomization). Set it to `false` for an
  executable that is always loaded at the same address. Android only runs PIEs, so that target rejects `false`. Only has
  an effect when linking.

## Targets

The compiler has backends for `x86_64-pc-linux-gnu`, `aarch64-unknown-linux-gnu` and `aarch64-linux-android` (see
[Android](#android)). Name the one you want under `targets` in the project config and as `--target` on the command line.

The distributable archives for linux, windows and Termux carry the C runtime of both linux targets, so the installed
`toolchain-config.yml` configures these backends and nothing further is needed, whichever of these hosts you installed
the toolchain on.

A compiler built from this repository is different: `toolchain-config.yml.dist` configures `x86_64-pc-linux-gnu`
alone and has the section for `aarch64-unknown-linux-gnu` commented out, because the aarch64 `Scrt1.o`,
`crtbeginS.o`, `crtendS.o`, `libc.so`, `ld.so` and `libunwind-aarch64.a` are not in the repository. Take them from a
distributable archive, from a cross toolchain (`gcc-aarch64-linux-gnu` and a libunwind configured with
`--host=aarch64-linux-gnu`), or from an aarch64 machine, and uncomment the section.

Mind that every backend in the configuration is read when the toolchain starts, and all the paths in it have to
exist by then, whichever target is being compiled.

### Android

`aarch64-linux-android` builds command line executables for 64-bit ARM devices with Android 11 (API level 30) or
newer. They link against the C library of Android, so they don't run on other linux systems, and executables for
`aarch64-unknown-linux-gnu` don't run on Android.

The distributable archives don't carry the C runtime for this target. Unless you compile [in Termux](#in-termux), it
comes from the Android NDK, which you have to install yourself (tested with r28c). Set `ndk-directory` in the section of
the target in `toolchain-config.yml`, or the environment variable `ANDROID_NDK_HOME`, to the directory of the NDK
version, e.g. `~/Android/Sdk/ndk/28.2.13676358`. The other targets work without it.

To run an executable on a device:

```bash
adb push runnable /data/local/tmp/
adb shell "chmod +x /data/local/tmp/runnable && /data/local/tmp/runnable"
```

Mind the licenses when you publish an executable: it contains startup code from the NDK, which is under the BSD 2-clause
license and the Apache License 2.0. That goes for executables compiled in Termux, too. The notices are in
`toolchains/llvm/prebuilt/<host>/sysroot/NOTICE` in the NDK.
