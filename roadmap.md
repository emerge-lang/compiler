This file describes the Items that are next on the TODO list. **This list is NOT EXHAUSTIVE!**

0. findings from alpha testing, to be implemented
   4. get the wording re. platform straight. Sometimes called backend, sometimes target, ...
   5. the file structure of the project config yaml is nonsensical from a user perspective. It needs
      1. build profiles instead of targets so users can configure debug vs release builds
      2. a mandatory build directory, with target output directories derived
   6. on slower machines, incremental debug builds are a blessing. look into making that possible; simply not recompiling stdlib would already help
   7. string == codepoint sequence isn't fully coherent, e.g. need to import emerge.core.utf8.codepoints to iterate codepoints
   8. utf8 encoding, at least to give String a ctor from U32 codepoints
   10. the number conversion functions are incomplete and their structure is unintuitive (reinterpret / lossless vs lossy)
   11. provide access to argv
   12. string functions
       * whitespace, e.g. trim()
       * parsing, e.g. split(delimiter), getAtIndex(UWord) -> S32 for codepoints
         * a static `"#"[0]` needs to be optimized to a codepoint value by the frontend; otherwise blows up runtime
   15. inference doesn't help with nested generics. E.g. given `var x: ArrayList<ArrayList<String>>`, `set x = ArrayList()`
       infers the inner type argument to be `Any`, incorrectly
   17. further simplify compiler-generated compound types. e.g. you cannot smart downcast a fs Entry to FileReader
   19. +=, -= etc operators
   20. basic sorting; for starters base this on a Comparator<T> interface, so lambadas later slot in nicely (e.g. `persons.sortBy(p => p.age)`)
   21. boxing memory leaks quickly become a problem for nontrivial programs, e.g. aoc26 dd0bf20 OOMs even on my 8GiB RAM moto edge 30 neo; completed on a 32GiB RAM hetzner VM, though
       * minimal case: `coerceAtLeast` boxes numbers, as every generic function does. 5 million calls of it on a U32 in a loop peak
         at 459MB
   22. compiling aoc26 dd0bf20 on aarch64 ubuntu 24 had LLVM crash
   23. the termux setup on my tablet is not configured for x64 or aarch64-linux, just for aarch64-android. It CAN cross-compile for both once configured; so why?
   25. the compiler overflows the stack on functions with many statements. 250 times `f((5 as S32).pow(2) == 25)` suffices;
       400 times `f(true)` is fine. `CTContext.resolveBaseType` recurses through the nested contexts
   26. the compiler overflows the stack when the bound of a type parameter mentions the parameter and cannot be resolved, e.g. given
       `class Max<T : Unknown<T>>`, `any: Max<*> = m`. Also happens when the name is ambiguous, e.g. for a user-defined `Comparable`.
       It's `TypeUnification.getFinalTypeFor` and `ErroneousType.instantiateFreeVariables` invoking each other
   27. number literals don't adopt the type inferred for a type parameter. E.g. `size.coerceAtLeast(3)` and `map[7]` need `3 as UWord`
       and `7 as U32`
   28. using a function as a setter without declaring it `set` is reported twice: once for the missing attribute, once as a missing
       member. The same was fixed for getters
   29. "T cannot be proven to be a subtype of T": when a `T` is read through a `read` reference, the error doesn't show that the
       value is only a read view of a `T`. E.g. `fn f<T>(r: read InputRange<T>) -> T = r.front`
1. ALPHA TESTABLE MILESTONE; At this point, the language should be powerful enough to tackle advent of code challenges.
    Todo: actually try and solve some!
2. integration tests: the harness is in, see [integration-tests/readme.md](integration-tests/readme.md). It compiles
    the emerge programs in `integration-tests/programs`, runs them and compares their output; CI does that with the
    toolchain from the linux tarball. Still open:
    * many more programs. The unit tests in the frontend test the negative cases; these should test the positive
      ones. E.g. that 2+3=5, refcounting, control flow + exceptions, ...
3. integrate valgrind into the integration tests and check every test case. Fix the memory leaks that are discovered;
   already known:
   1. call arguments that are neither anchored nor reference-counted leak, e.g. `sumS32(holder.data!!)`:
      `BoundInvocationExpression` increments their reference count before the call, but after the call only drops
      the arguments that were reference-counted to begin with. A `capture` parameter passed on is such an argument:
      `fn f(capture a: read Array<S32>) = a.slice(1, 2)` leaks a reference to the array, and so does `arr[r]` with a
      range value `r`, because `Array.getAtIndex(UWordRange)` is such a function
   2. `f()!!.member` leaks the result of `f()`: the temporary from the invocation is never dropped when the
      not-null assertion and member access are chained onto it. Assigning it to a variable first doesn't leak
   3. autoboxes leak at conversion sites that have no owner: a box (`S32Box`, `ArrayBox`, ...) created for the result
      of an `if`/`try` branch or a `?:`, or for a temporary whose declared type differs from the value's, is never
      dropped. An `ArrayBox` keeps its array object alive with it, but never dangles (see item 26 for one that
      does). Assignments, returns and invocation results move or drop their boxes correctly, and so do call
      arguments boxed from an array
   4. a primitive boxed for a call argument of a generic parameter type is never dropped: `consume::<S32>(i)` for
      `fn consume<T>(x: T) {}` and `Holder::<S32>(i)` for `class Holder<T> { v: T = init }` leak one `S32Box` per
      call (`prepareArgument` in codegen.kt only drops the boxes of array slices)
   5. strings leak in shapes not narrowed down yet, each once per evaluation:
      * every result of `S32.toString()`, also when assigned to a variable first and passed on from there
      * the result of `fn mk(name: String) -> String = "hello, " + name`, whether passed directly to another call or
        assigned to a variable first. The same concatenation of a member variable (`"hello, " + self.name`) doesn't
        leak
      * `stdout.println(lazy.value)` leaks the value of a `Lazy<String>` once, while `x = lazy.value` doesn't
4. Autocopy / pass-by-value: passing a borrowed `UWord` into a capture slot isn't possible. A `.copy()` call is trivial
   to resolve this; the compiler should automate this:
   1. define a general `Copy` trait/interface
   2. define an empty `Autocopy` on top of that
   3. when a borrowed `Autocopy` is assigned to a `capture` slot, the compiler should insert `.copy()` automatically
   4. make all core primitives (and string!) implement `Autocopy`
5. string templates
      * interpolation like in Kotlin instead of concatenation like in Java or D
      * make that work with the Printable interface. So e.g. a template "a ${x} b ${y} c" desugars to an
        memory-buffered printstream, with calls to put of "a ", x.printTo(...), " b ", y.printTo(...), " c"
6. documentation and presentation
   * from a user perspective. Github pages?
     * language syntax and semantics, maybe a good tutorial
     * design decisions, philosophy and reasoning
   * from a maintainer perspective
     * compiler architecture
     * llvm patterns
     * debugging techniques
   * add fix suggestions to diagnostics; this should also make them much more comprehensible
7. user tooling
   * language server and VSCode plugin
   * think about an assistant, e.g. taking care of these tasks
     * manage installed toolchain versions, at least on linux
     * automate grunt work like
       * setting up a new project including bazel build
       * adding modules or dependencies to existing projects
       * if emerge ecosystem/libraries are already a thing: manage dependencies
8. improve type inference: e.g. given `var x: Array<mut Foo?>`, writing `set x = Array.new(10, null)` gives an error
    because the `null` stays typed as `Nothing` and doesn't react to the `mut Foo?` type from the slot.
    * the explicit type arguments of a call give its arguments their expected types only where there is a single
      overload: with several, a numeric literal argument takes a type only from parameters declared with a numeric
      type (`inferTypesOfNumericLiteralArguments`)
9. a file-private class having a default-visibility member of another file-private class, that should be fine.
   Right now, emits an error (see e.g. LinkedList.em class Node)
10. Function types
    1. add function types to the grammar and type system.
       * do it like Kotlin where function types are syntax sugar for `FunctionN<...>`?
         (`(A, B) -> C = emerge.core.Function2<A, B, C>`)
    2. closures that capture a token must become tokens themselves (rule 6 in [](docs/tokens.md)).
    3. deal with the higher-order-function throwyness: the simple case is a borrowed function type, but more
       flexibility might be necessary
    3. `emerge.core.Lazy` takes a function instead of a `LazyInitializer`; its type has to say that the
       closure captures only `const` data and no token (see [docs/tokens.md](docs/tokens.md#internal-mutability))
    3. implement references to top-level functions
    4. implement `foo()` where `foo` is an expression of a function type
       * !! edge case: `objectRef.foo()` where `foo` is a property of a function type
    5. implement lambda functions
       * syntax idea
         * single expression lambda: `fn (a, b) -> a + b`
         * code-chunk lambda: `fn (a, b) -> { ... ; ... ; return x }`
         * what about implicit `it` for single-parameter function types? `fn -> it.foo` and `fn { it.foo }`?
    6. implement last-argument lambdas like in Kotlin?
       * `fn a(p1: S32, p2: () -> Unit)` and invoke like `a(3) { /* lambda body */ }`
    7. a builtin that bridges from `nothrow` code into throwing code, e.g.
       `intrinsic nothrow fn panicOnCatch<R>(action: () -> R) -> R`. It runs `action` and panics on every
       `Throwable` that `action` throws, `Error`s included. This is needed because `try`/`catch` can't do it:
       `Error`s pass through every `catch` (see [design.md](design.md#errors-are-not-caught)), so today a
       `nothrow` function cannot call anything that may throw.
       * TODO once it exists: `Array.copy` is `nothrow` and panics on bad bounds only because `String.plus`
         and through it `emerge.core.reflection.Type.toString` have to be `nothrow`, for the message of a
         `CastError`. Make `Array.copy` throwing again, and have `Type.toString` use this builtin instead
11. functional-style collection operations
    1. start simple with forEach
    2. go on with filter, map, fold, ...
    3. more tricky: make sure the code emitted by LLVM doesn't actually do all the allocation. A chain of maps and filters
       should be compiled down to a single loop.
12. import aliases: `import emerge.platform.print as platformPrint`, `import emerge.std.HashMap as DefaultMutableMap`
13. optimize reference counting; see [](refcounting optimizations.md)
    * for this, the logic to determine where reference counts are needed must move from the LLVM backend to
      the frontend; the frontend has the tools to deal with the complexity, the backend doesn't. Especially
      temporary values are BAD offenders
14. generic code can't hand an `own` value through and keep it `own`. Type parameters are never bound to an `own`
    type, as generic code makes any number of references to a value of type `T`; `own T` on a parameter or return
    type is an `own` reference to a value of the type argument (see [docs/freezing.md](docs/freezing.md))
    * `Array.slice`, `Array.sliceOrPanic` and `Array.getAtIndex` with a range are declared
      `fn slice<A : read Array<out Any?>>(capture self: A, ...) -> A`; the slice of an `own` array used to be
      `own` and is `mut` now, so it can't become a `const` array anymore. Same for every function of the shape
      `fn keep<A : read Foo>(capture self: A) -> A`.
      Possible fixes, undecided:
      * a second function with the mutability on the parameter and return type:
        `fn slice<A : ...>(capture self: own A, ...) -> own A`. Needs either another name, or overload
        resolution that prefers it for `own` arguments; and a second intrinsic in the backends
      * type parameters that opt in to being bound to `own` types, in whose scope a value of that type is
        treated like an `own` one: capturing it ends its lifetime (compare `~Copyable` in Swift)
      * make `own` a property of the variable/parameter/return value instead of the type, like `borrow`; then
        the question doesn't come up in the type system at all, but every expression has to carry it
    * a container that holds `own` values (`Channel<T>`, `Mutex<T>` with `fn take(self: mut _) -> own T`)
      can take them through a parameter typed `own T` into an owned slot, but can't give them back as `own`: a `T`
      read from a slot is one more reference to it. Needs an operation that takes a value out of a slot, swapping
      something else in, or intrinsics; the same as moving owned elements (item 29)
    * a variable declared without a type and initialized from such a call is `read`, not `const` as it is for an
      `own` initializer: `y = g(Foo())` is a `mut Foo` joined with the `const` of the declaration. The expected
      type only takes part in inference when the variable has a declared type
15. optional parameters
    * parameter with default value is optional
    * affects overload validation and resolution
    * default value should be evaluated on the caller side because it allows to keep the
      ABI calling conventions
      * as a consequence, only the initial declaration of a function can declare default values,
        overrides cannot
16. Declaration-Site variance
    * support declaration-site variance: `class Pair<out A, out B> { ... }`. Anticipated problems:
      * assignment to member vars that have a generic type referencing an in/out type parameter can only
        be assigned on construction -> must not be "var"
      * the code generated in the constructor for the assignment won't validate, precisely because it's
        not generally valid to assign to an out-variant/in-variant member var -> needs an exception
      * it was partially supported before; some test-cases are already present but disabled
17. named arguments
    * allow to change the order of arguments? It's important to keep the evaluation order on the
      calling side to match the order of the arguments as passed, not as declared
18. threading
    A big point with the explicit-mutability types is to simplify multithreading (though, the other
    big benefit of them is the assemble-then-return-as-const pattern). Avoiding the complexity of 
    having a `shared` mutability like D allows to infer some properties necessary for multithreading:
    * mutable global state as in D: it is not shared across threads. Each thread has its own copy,
      starting a new thread re-initializes the mutable global state as defined in the source (as opposed
      to copying it from the parent thread).
      * maybe even ditch global state all together? Is that feasible / sensible?
    * "Dont communicate by sharing state, share state by communicating": there are no shared objects between
      threads. We'll have an actor model like Go or Erlang, where each thread as a (typed) inbox and receives
      messages from other threads on which it can act.
    * When sending a value to another thread, that thread gets a _deep copy_ of that value. This avoids having
      to do the runtime reference counting with atomics. It is only allowed to send `immutable` references
      to other threads. This has two crucial benefits:
      * it makes the necessary copy operation opaque / hide-able
      * it prevents the possibility of sending resource pointers (like file handles) to other threads (these
        are always mutable), avoiding the un-solvable problem of "how do i make a copy of a resource pointer?"
      * It can be optimized in the guts of the channel impl: if a value is to be sent to another thread
        and its reference count is `1`, then no copying is necessary.
    * there should be ready-made open-source Erlang-like channel implementations in C that the stdlib can
      use, making it feasible to implement
    * This complicates lambda literals that capture values by reference. Is it possible to copy these?
      Or should lambda literals that capture references have `read` mutability to prevent them from being
      sent across threads? This is important to get a decent WorkerThread/ForkJoinPool API.
    * On the matter of ForkJoin/WorkerThread: this would necessitate a Futures API:
      ```
      val futureVal: Future<S32> = forkJoinPool.submit({ doExpensiveComputation() })
      ```
      Which brings the important question to the table: Push-Based or Pull-Based futures?
    * the `take` function of a `unique class` has to be thread-safe: one instance per _process_, whichever thread
      asks first. Today the flag that knows whether the instance was handed out is a global variable like any
      other, which makes it thread-local (the LLVM backend emits globals as such), and `take` reads and sets it
      in separate steps. With threads the flag has to be one per process, and checking and setting it one atomic
      step; a constructor that throws has to release it again. See `UniqueClassCode` in the frontend.
19. review which other predefined classes should be declared `: const Any`: `String`,
    `StackTraceElement` and the boxes of the platform module (`S32Box`, ...) are never mutated after construction.
    Declaring them const changes what their fields read as and lets their values fit any mutability
20. diagnostics about the static bound of a type variable show the other type variables in it, not their values:
    `b.ordered(Bad())` with `b: Box<Num>` and `fn ordered<T : Ord<in E>>` reports `Required: read Ord<in Var(E)>`
    instead of `read Ord<in Num>`
21. parentheses in type notation, to group: `(A & B)?`. Today a nullable intersection can only be written with every
    component nullable, `A? & U?`, from which ofComponents builds `(A & U)?`; that spelling hides that the components
    get narrowed (`U?` with `U : Any?` becomes the component `U!`)
22. `Array.trimmed` (and `String.trimmed` on top of it): copies a slice into a fresh array object of exactly the
    slice's size, so the rest of the base array can be freed. `U64.toString` returns a slice of its 21-byte buffer,
    keeping the entire buffer alive for as long as the string lives
23. various optimizations collected over time
    * static dispatch for mixed-in functions when the concrete type of the mixed-in object is known
      at compile time
24. runtime type information is allocated per call: a generic function calling another generic function with
    a type argument that mentions its own type parameters (`Array<T>`, `T?`) builds `NamedType`/`TypeArgument`
    objects on every call (`lowerReifiedType` in the LLVM backend). Cache them per call site, or intern
    structurally equal types
25. if interfaces ever get default method implementations, their type parameters need runtime type information
    too: a per-class vtable entry mapping the interface's type parameters to the class's hidden fields
26. an `ArrayBox` passed through a generic constructor parameter and back out through a generic return value is
    freed twice (valgrind: invalid reads, writes and frees in the destructors):
    ```
    interface Source<T : const Any?> : const NonToken {
        fn produce(self: const _) -> T
    }
    class Constant<T : const Any?> : Source<T> {
        v: T = init
        override fn produce(self: const _) -> T = self.v
    }

    numbers: const Array<S32> = [1, 2, 3]
    c: const Source<const Array<S32>> = Constant(numbers)
    x = c.produce()
    ```
    The box held by `c.v` loses one reference too many; the same shape with a boxed `S32` has no invalid accesses

27. the initialization of variables doesn't consider that a branch which is guaranteed to return or throw never reaches
    the code after it:
    ```
    x: S32
    if cond() {
        return
    } else {
        set x = 1
    }
    use(x) // reported as possibly uninitialized
    ```
    The joins after branches can leave such branches out per `EphemeralStateClass` (`joinsOnlyBranchesThatCompleteNormally`,
    built for the smart casts). `VariableInitialization` (and maybe other classes) could opt in, too; it changes
    existing analyses, so it needs its own tests.
28. Diagnostic clarity
    1. superfluous warning: given `Class X { y: S32 = 0 }`, `x: X?`, then `z: S32 = x.y ?: 1` produces two diagnostics:
       an error that `x` may be null: correct  
       a warning that `.y` is never null and thus the `?: 1` would be superfluous  
       In this case, the warning should be omitted, preferably by having `.y` report type `S32?` because the receiver is nullable
    2. with only a getter defined for a virtual property, `set o.v` should report that `v` is readonly, not that "X does not have a member named v".
    3. suppress "does not override anything" if the function signature contains erroneous types
    4. suppress "intersection can be simplified" if any of the intersected types has or contains an erroneous type
29. freezing and ownership (see [docs/freezing.md](docs/freezing.md)), left for later:
    * a constructor call doesn't infer `ref` from the type it is assigned to: `h: own Holder<ref mut Box> = Holder(b)`
      needs `Holder::<ref mut Box>(b)`
    * a getter returning `T` from a `read` receiver needs a mutability parameter, `fn get<^m>(self: ^m _) -> ^m T`;
      a `read` receiver could be one implicitly
    * moving owned elements: `Array.copy` copies references, so shifting the elements of an `ArrayList` shares them
      for a moment; an intrinsic `Array.move` would keep the array the only owner
    * closures: capturing into an own object graph (item 10)
    * `read` on a member whose type is a type parameter restricts only the class' own code: `value: read T` in a
      `Holder<mut Box>` holds a `mut Box` and gives one back, because `m T` means "a `T` whose mutability is
      assignable to `m`" (see `GenericTypeReference.withGivenMutability`) and nothing but a `mut Box` can enter the
      slot. A concrete `value: read Box` does restrict what readers of the member get. The two look alike and mean
      different things; decide whether the parametric one should restrict the same way, or give the difference a name
      in the docs
    * a decorated member variable whose declared type is not a single named type (an intersection, a union, or no
      type at all) is not tied to the mutability of the object: `bindConstructorAndMemberVariables` puts the
      constructor's mutability parameter only on a `NamedTypeReference`, so `^M` stays unbound and
      `class W : NonToken { decorates value: Marker & Other = init }` constructs a `read W` for every argument,
      never a `mut` or `const` one
    * `InMemoryPrintStream.copyToByteArray` copies the bytes (TODO in `inmemory.em`). Freezing the bytes along with
      the stream is possible now, but an `ArrayList` keeps its elements in an `Array<X?>` with room to spare; it
      would need to hand over its storage, trimmed (item 22) and as an `Array<X>`. `copyToArrayOfConst` is a
      function of its own because only an `ArrayList` of `const` elements can be copied into an `own` array
30. a hermetic linux toolchain for bazel: `emerge_toolchain_on_linux` in `bazel/rules_emerge/toolchain.bzl`
    invokes `/opt/emerge-toolchain/$VERSION`, so bazel neither downloads nor verifies what it runs, unlike on
    windows where an `http_archive` fetches the release ZIP by checksum. Doing the same with the linux tarball
    needs more than another `http_archive`: the tarball deliberately ships no `jre`, `dist/linux/all/configure.sh`
    symlinks a JVM found on the system, so a hermetic setup also has to bring a JDK 25 along - either
    `rules_java`s `remote_jdk` or `@bazel_tools//tools/jdk:current_java_runtime`. It also adds a URL and a
    checksum per linux host architecture to `MODULE.bazel`, which `.github/workflows/release.yaml` then has to
    rewrite alongside the four windows ones.
31. dead code removal: every program is compiled together with all of the stdlib and the platform module, whether it
    uses them or not, so compile times grow with the stdlib. For a small program, roughly half of the LLVM bitcode
    is unreachable. Open where to do it: in the frontend, in the backend, or some of it in each

## Future features

### Refactoring bucketlist

* denote all identifiers quoted from input source that appear in diagnostics. Is already done
  sporadically -> do systematically
* give every diagnostic type a code (like typescript does)
* make CTContext.findInternalVariableName and .findInternalTypeName work before binding is complete
  If they are called before, they will settle imports. And some imports might decide they are erroneous
  because the symbol they import will only be bound later.

### Feed LLVM with all info available

Without targeting specific optimizations, it probably still helps performance to feed LLVM all information that is
available. These are possible (not exhaustive):

* `zeroext` / `signext` on numeric and boolean return values
* `dereferenceable(<n>)/dereferenceable_or_null(<n>)`
  * parameters
  * return values
  * stack read results
  * heap read results (object member access)
* `nofree` for borrowed parameters
* `noundef` - for everything??
* `readnone` - for unused parameters
* `readonly` - for readonly/constant parameters
* `nounwind` on functions, as exceptions use the regular return path in LLVM
* `inbounds` on most getelementptr instructions. the current DSL already goes.to great lengths to ensure that, so it's probably safe to assume the constraints for `inbounds` are never violated
* `nosync` on all/most emerge functions. the language is single threaded right now. once multi threading comes in the form of executors and channels, the channel API must somehow be made to not have the `nosync` attribute
* weights for branches
  * mark the exception path on function invocations as unlikely
  * mark the exception branch on fallible math as unlikely
  * loop header conditions should be heavily likely - after all, loops are supposed to be run often

### Forced Type Mutability

For some types, certain mutabilities don't make sense. E.g. a `const Weak` doesn't make any sense 
as the weak reference can turn `null` at any point.
For primitive number types (and for strings, too, probably), mutability doesn't make sense, so they
can always be `const`.

-> Allow the programmer to express this in the type definition

Could e.g. be

```
const class S8 { }

read class Weak<T> { }
```

For `Weak`, this is a bit tricky. `read` is the middle ground between `const` and `mut`, so declaring a
class as `read` doesn't say to which side it should gravitate. It might need to be `read|mut class Weak<T>`

### API comparison tool

A tool that can compare the source-code API of two modules. This can fulfill two use cases:

#### Help with library versioning

When releasing a new version of a library that is of the same major version as the previous release, automated tooling can
assist in assuring backwards compatibility by ensuring the new version doesn't break any source-level APIs. This could work
as a tool that can be given two versions of the same module and would output:

```
class ToolOutput {
  breakingChanges: List<ApiChange> = init
}

interface ApiChange {
	location: Span
	message: String
}
// and then e.g.
class TypeRemoved : ApiChange {
	name: CanonicalElementName
	override message = "Type ${name.simpleName} is no longer available."
}

// given
class Span {
	file: String = init
	fromLine: S32 = init
	fromColumn: S32 = init
	toLine: S32 = init
	toColumn: S32 = init
}
```

So, to the user, it could be shown like this:

```
[ERROR] Breaking change in minor version release: Type com.foo.bar.Frobnicator is no longer available.

in previous/src/Frobnicator.em:
   9 |
  10 | class Frobnicator {
     |       ^^^^^^^^^^^
  11 |
```

#### Assuring portability of emerge code

The `emerge.platform` module already has it's API defined in [backend-api](backend-api/src/main/emerge/noop-backend-platform).
To assure that code outside of `emerge.platform` remains portable, the build process of the compiler should assure
that all implementations of `emerge.platform` expose the **exact same** API as the abstract module. This makes sure that
all platforms implement the complete API, **plus** it makes it impossible for some emerge code to be tied to a specific
platform because the platform is not allowed to expose APIs exclusive to itself.

### Invariants

Steal from D

Classes and traits can define invariants. Those are checked
* after construction
* at the end of each method that can modify the receiver

```
class Foo {
    var x: S32 = init
    
    invariant {
        assert(x.rem(4) == 0)
    }
    
    fn addToX(self: mut _, valueToAdd: S32) {
        prevX = self.x
        set self.x = 3 // this does not trigger the invariant
        set self.x = prevX + valueToAdd
        // here, the invariant gets checked
    }
}

a = Foo(3) // panics due to the violated invariant
b = Foo(4) // okay
b.addToX(4) // this works; the temporary violation of the invariant is ignored
b.addToX(3) // this panics due to the violated invariant
```

#### Contract programming

Also steal from D?

### Emergent properties
Statements about the state of an object, e.g. isAbsolute on Path:
```
class Path {
    val segments: Array<String>
    property Absolute(self) = self.segments[0] != ""
}
```
It is derived from fields of an object. Because of mutable objects, it can only read fields that
are constant across the lifetime of the object. These could be marked with `final`, so e.g. interfaces
can declare properties, too, regardless of how the values are implemented. On all impls of final fields,
the compiler then has to verify that the field is not mutable, assigned at construction time or derived only
from other final fields.
Alternatively, the property could declare `immutable` on the `self` argument, making the property only available
on `immutable` references to that type, e.g.:

```
class List {
    property Empty(immutable self) = size == 0
}
```

You could then reference these properties in APIs, further strengthening the contract:
```
fun reduce(readonly self: List<out T> + !Empty, reductor: (T, T) -> T) -> T {
```

And callers would then first have to check for that property, smart-casts enabling sane UX:
```
val myList: List<S32>
val result: S32 = if (myList !is Empty) myList.reduce(S32::plus) else 0
```

Properties could also subtype each other, meaning that one property implies the other:
```
class List {
    property Empty(immutable self) = size == 0
    property Singleton(immutable self) : !Empty = size == 1
}
```

#### What's the purpose?
This could enable some level of dynamic typing: properties are simple types, and can be present
on a value based on its state, not based on the implementation. Simplifies inheriting multiple
interfaces in the presence of multiple implementations.

### CTFE

How complicated? Running stuff is probably easy, deducting *what* to run is probably hard.
Also, the CTFE needs a strict timeout (maybe user-configurable?) so when it runs an infinite loop,
it eventually continues.

[1]: https://openjdk.org/jeps/447
