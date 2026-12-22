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

## Options of a target

These go next to `output-directory` in the project config:

* `position-independent-executable`, defaults to `true`: whether to build a position independent executable (PIE). The
  OS loads these at a different address each time (address space layout randomization). Set it to `false` for an
  executable that is always loaded at the same address.

## Targets

The compiler has a backend for `x86_64-pc-linux-gnu` and one for `aarch64-unknown-linux-gnu`. Name the one you want
under `targets` in the project config and as `--target` on the command line.

The distributable archives carry the C runtime of every target, so the installed `toolchain-config.yml` configures
every backend and nothing further is needed, whichever host you installed the toolchain on.

A compiler built from this repository is different: `toolchain-config.yml.dist` configures `x86_64-pc-linux-gnu`
alone and has the section for `aarch64-unknown-linux-gnu` commented out, because the aarch64 `Scrt1.o`,
`crtbeginS.o`, `crtendS.o`, `libc.so`, `ld.so` and `libunwind-aarch64.a` are not in the repository. Take them from a
distributable archive, from a cross toolchain (`gcc-aarch64-linux-gnu` and a libunwind configured with
`--host=aarch64-linux-gnu`), or from an aarch64 machine, and uncomment the section.

Mind that every backend in the configuration is read when the toolchain starts, and all the paths in it have to
exist by then, whichever target is being compiled.
