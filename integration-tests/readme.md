# Integration tests

Each directory in [programs](programs) is an emerge program. `ProgramTests` compiles every one of them with the
built toolchain, the way a user would (`java -jar toolchain.jar ... compile-project`), for the selected target, then
runs the binary and compares what it does with what is written down next to the sources.

The unit tests of the frontend cover what the compiler rejects. These tests cover that what it accepts does the right
thing when it runs.

## Adding a program

```
programs/
  myprogram/                the module is named like the directory
    src/                    all sources; their package is myprogram, or a package below it
      main.em
    expected-stdout.txt     required: the exact standard output
    expected-exit-code.txt  optional, defaults to 0
    arguments.txt           optional: arguments after argv[0], one per line
    environment.txt         optional: additional environment variables, one NAME=VALUE per line
    uses.txt                optional: additional modules that the root module uses, one per line
    valgrind.txt            optional; if it exists, valgrind must find no memory errors or leaks
    modules/                optional: further modules. The module myprogram uses all of them
      mymodule/             named like the module
        src/
        uses.txt            optional: names of the other modules that this one uses, one per line
```

An empty line in `arguments.txt` is an empty argument. In `environment.txt`, only the first `=` separates the name
from the value, so the value may contain `=` itself. The arguments and environment apply to ordinary and valgrind
runs. A root `uses.txt` can name a builtin module such as `emerge.ffi.c`. Modules under `modules/` are used by the
root module automatically and do not need to be listed there.

Every program is compiled in two ways: as a whole, with `compile-project` and a profile with `whole-program`; and module
by module, with `compile-module` and `link`. It has to behave the same.

The standard error output is not compared, as stack traces contain addresses. It is shown when a test fails.

Keep the output deterministic, and print a line for everything worth checking: a program that crashes or misbehaves
should not be able to produce the expected output by accident.

A program with a `valgrind.txt` is run a second time, in valgrind. It fails on invalid accesses to memory and on
allocations that are definitely lost. The content of the file is not relevant. Programs that end with an uncaught `Error`
don't have one, because what is alive then is never released. [valgrind.supp](programs/valgrind.supp) lists what is not a mistake.

## Running them

The tests run in the `integration-test` phase of maven, not in `test`: what they test is the runnable jar, which only
exists once the toolchain module is packaged.

### Against the toolchain built in the working copy

```
mvn -pl toolchain -am package -DskipTests
mvn -pl integration-tests verify
```

This uses `toolchain/target/toolchain.jar` and the `toolchain-config.yml` in the root of the repository. Create that
file from `toolchain-config.yml.dist`; it is not in git, as its target configurations say where LLVM and the C
runtime files are on the host. Mind that the second command does not rebuild the toolchain.

### Against an installed toolchain

```
mvn -pl integration-tests verify -Demerge.integration-tests.toolchain-dir=<directory>
```

The directory is laid out like the distributable archives: `bin/toolchain.jar`, `toolchain-config.yml`, and
optionally a `jre`. Without a `jre`, the JVM that runs the tests also runs the toolchain.

### On Android

```
mvn -pl integration-tests verify -Demerge.integration-tests.target=aarch64-linux-android
```

This compiles for Android and runs the programs through `adb`, on the connected device or emulator. If there is more
than one, name the one to use in the environment variable `ANDROID_SERIAL`. An x86_64 emulator does as well, if its
system image can run arm64 binaries: `adb shell getprop ro.product.cpu.abilist` has to list `arm64-v8a`. The
"Google APIs" image of API level 36 can, the one of 33 cannot.

The toolchain configuration has to contain a target configuration for `aarch64-linux-android` under `targets:` and
has to find the NDK; see [the documentation](../docs/toolchain-without-bazel.md#android).

### In Termux

`termux/run-programs.sh <toolchain directory> <programs directory>` does the same as the tests, for the toolchain
archive for Termux. It is a script because it has to run where the toolchain does. The CI runs it with `--compile-only`
in the docker image of Termux, whose C library is too old to run the programs. `--compile-only <target>` compiles for one
of the linux targets instead of for Android.

### Requirements

Running a Linux binary must be possible: either the tests run on an x86_64 or aarch64 Linux host, or on Windows
with a working `wsl.exe` for the same architecture. For the programs with a `valgrind.txt`, `valgrind` must be
installed there; on Android, they are only run without it.

When the toolchain or a way to run the binaries is missing, the tests fail and say what is missing. With
`-Demerge.integration-tests.optional=true` the programs are skipped instead, and the reason is printed.

What the compiler wrote, along with the project configuration generated for it, is kept in `target/programs/<name>`.
