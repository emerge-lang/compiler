# Tokens

How emerge keeps effects visible in function signatures: the rules, why they are what they are, and where the
compiler implements them.

## The idea

A function can only reach state outside of the program, or state shared across the program, through a _token_
it was passed. There are no function modifiers for effects (`pure`, `read` and `mut` functions are gone), and no
mutable global variables. The mutability of the token reference, `read` or `mut`, says whether the function
observes that state or changes it.

A token is an object that stands for state outside of itself. The type system keeps it visible: a reference
whose type says "no token" never leads to one.

```
fn greet(borrow out: mut PrintStream) {    // can write to that stream, and to nothing else
    out.println("hello")
}
```

## Tokens, non-tokens, and types that may be either

An object is a token or it is not, and its class says which: a `token class` makes tokens, every other class
does not. A type says one of three things about the objects behind it:

| the type                                                  | its values             |
|-----------------------------------------------------------|------------------------|
| a `token class` or `token interface`                      | are tokens             |
| a class not declared `token`, `NonToken` and its subtypes | are not tokens         |
| any other interface, `Any`                                | may or may not be ones |

```
token interface Clock {                           // every implementation is a token
    fn now(self) -> Instant
}
token class BufferedPrintStream : PrintStream {   // a decorator: is a token and holds one
    inner: mut PrintStream = init
}
interface Iterator<T> {                           // may be a token: an iterator over the lines of a file is one,
    fn next(self: mut _) -> T?                    // an iterator over an array is not
}
interface Shape : NonToken {                      // no implementation is a token
    fn area(self) -> F64
}
```

`Any` is the top type and takes every value, tokens included. `emerge.core.NonToken` is an interface below it.
Every class that is not declared `token` is a subtype of `NonToken` without saying so; an interface is one where
it inherits from it.

An interface describes behaviour, and whether an implementation of it reaches outside of itself is up to the
implementation. So an interface says nothing by default, and a token class implements it like any other class
does. `emerge.std.io.PrintStream` is such an interface: a stream to a file descriptor is a token, a stream that
collects text in memory is not. Code that needs a value of an interface which is no token says so:
`Iterator<S32> & NonToken`.

A type argument counts: `Box<SystemClock>` may hold a token though `Box` is no token class, so a type that
mentions a type which may be a token may be one itself. That is decided per instantiation; `Box<S32>` is no token.

## The rules

1. **A token is never frozen.** An `own` value becomes `const` only if its type cannot be a token. `const T` can
   be written for a `T` that may be a token, and its values are no tokens, as nothing else gets to be `const`. It
   is rejected for a token type, which has no `const` values.
2. **A class says what it holds.** A class with a member variable whose type may be a token must be declared
   `token`, or inherit from `NonToken` in writing. In a class that inherits from `NonToken`, such a type is
   narrowed: `pet: Animal` is `pet: Animal & NonToken`. A type parameter of the class is left as it is; the
   instantiation decides.
3. **No forgetting.** A value whose type may be a token is not assignable to a type that cannot be one, at any
   mutability. Apart from that, assignability is subtyping, and a token class is no subtype of `NonToken`.
4. **Type parameters.** A `T` may be bound to a token type, as its bound is `Any?` unless it says otherwise. So
   generic code cannot freeze a `T` or a type that mentions it, and cannot assign it to `NonToken`. `T : NonToken`
   excludes token types and allows both. This is what rules 1 and 3 say about a type with that bound; there is no
   separate mechanism. A type argument with `in` variance reads as `Any?`, which may be a token.
5. **Interfaces.** Every implementer of a `token interface` is a token class or a token interface, and has to say
   so. No token type inherits from `NonToken`.
6. **Closures.** A closure that captures a token is a token. _Not implemented:_ it comes with function types
   ([roadmap](../roadmap.md) item 10).

### What the rules guarantee

* No token is reachable from a reference of a type that cannot be a token. So `const` data never contains a
  token, and neither does a `NonToken`.
* A function with no type in its signature that may be a token cannot touch external state, whatever the
  mutability of its parameters. The exceptions are the [runtime special cases](#runtime-special-cases) and
  [the trust boundary](#the-trust-boundary).

Rule 3 is what makes this hold. Without it, a token could sit behind a field of type `NonToken` in a class that
freezes, and stay usable there: a `ref` field keeps its mutability when read through a `const` reference (see
[freezing.md](freezing.md)), and an owned one freezes along with its holder, which rule 1 forbids for a token.

Subtyping stays one transitive relation: a token class that implements `Iterator<T>` is a subtype of it, `self`
in `Iterator<T>` may be a token, and nothing needs an exception for the receiver of a call.

### What they do not guarantee

That a `read` reference to a token only observes. It holds of the tokens provided by the platform module, and of a
token class as long as it holds no `Cell` (see [internal mutability](#internal-mutability)). A token class with a cell
decides what it offers through a `read` reference, and its author is trusted with that: a `read S3Bucket` sends
queries through a socket it has to write to. Nothing is forged by it, as whoever constructed the bucket had the
`mut` socket to give. There is no way to offer the distinction of `read` and `mut` to the users of a library
without trusting its author on it.

### Consequences elsewhere in the type system

**Variables.** A variable that is not `var` and has no mutability written is `const`, and an `own` value assigned
to it freezes. Where the type may be a token it is `mut` instead: `counters = Counters()` is a `mut Counters` for
a token class `Counters`.

**Combined mutabilities.** That a `const` type is no token has to survive where mutabilities are combined:
`mut A & const A` is `own A`, and so is a `const T` whose `T` is bound to `mut A`. Neither says "no token"
anymore, so the result is intersected with `NonToken`. An intersection is no token if one of its components is
none, and assigning it component by component must not lose that; so an `own` component of such an intersection
is also tried as the `const` it can become: `own Animal & NonToken` freezes into `const Animal`.

**Common supertypes.** The closest common supertype of two types that cannot be tokens is `NonToken`, not `Any`.
Where one of the two may be a token, their common supertype may be one as well, or it would be no supertype of
that one by rule 3: `Shape` and `Box<Clock>` have `Any` in common though both classes are below `NonToken`, and
`own Clock` and `const Any` have `read Any` in common, not `const Any`.

**Casts are checked at runtime.** `x as NonToken` is accepted by the compiler for an `x` that may be a token,
and fails at runtime if it is one: `is` and `as` apply rule 3 to the type of the object, its type arguments
included. The runtime knows of every base type whether its instances are no tokens, and that a class is a
`NonToken` without saying so. So a `Box<SystemClock>` is no `NonToken`, a `Box<S32>` is, and no cast forgets a
token. A cast cannot freeze one either: only an `own` reference can be cast to `const`, and that fails for an
object that may be a token. The mutability of the reference is checked as well: a cast cannot make a `read`
reference to a token a `mut` one.

`t is Named` on a token is fine. Once there are smart casts, it narrows `t: SomeToken` to `SomeToken & Named`,
which is still a token type.

**Destructors** need no rule: see [class-destructors.md](class-destructors.md).

## Global variables

A top-level variable cannot be `var`, and its type must be `const`. A type argument in it may be `read`
(`Array<String>` is an array of `read String`), but not `mut` or `own`. The initializer of a global cannot obtain
a token, so it cannot have effects.

There is no replacement mechanism for mutable globals. State that the whole application shares is created in
`main` and passed down, as a parameter or captured in a field at construction:

```
token class Counters {      // `token` is optional here; it keeps the state from being frozen or forgotten
    var requests: S32 = 0
}

fn main(world: mut World) {
    counters = Counters()
    serve(StandardOut.take(world)!!, counters)
}
```

The reference to the state is its own key, and as granular as a key can be. An implementation of an interface
function receives only what the signature of that function passes; state it needs beyond that it has to capture
when it is constructed.

## Where tokens come from

Any code can construct an instance of a token class it can see the constructor of; that grants nothing, as the
object reaches only what it was given. Authority over state outside of the program comes from the root, directly
or through a `unique` class.

**The root** is `emerge.platform.World`, a token class with one instance per process. Its constructor is private
to the platform module, and it has no members. It stands for the state of the process that no emerge value holds, which
includes whether each `unique` class has handed out its instance.

**`main`** is not generic and returns nothing. It takes no parameters, or any of the following, at most once each and in
any order:

* `world: read World` or `world: mut World`: the root token. The author chooses the mutability.
* `args: const Array<OsString>`: the command-line arguments, including `argv[0]`, in their original order.

Other parameter types and mutabilities are rejected. For example:

```
fn main(args: const Array<OsString>, world: mut World) {
    out = StandardOut.take(world)!!
    out.println(args[0].toString())
}
```

`emerge.core.OsString` is a string as the target OS stores it: raw bytes on Linux, and it cannot contain NUL.
`OsString.of` converts a UTF-8 `String`, and `OsString.ofBytes` constructs one from raw bytes. `toString()` converts
back to a UTF-8 `String` and throws a catchable `InvalidUtf8Exception` if the bytes are not valid UTF-8; the raw
`bytes` remain usable after that error.

`emerge.std.process.ProcessEnvironment` is a unique token obtained with `ProcessEnvironment.take(world)`. It
implements `Map<OsString, OsString>`. Every lookup and mutation goes through libc, so changes made by Emerge code
are visible to C code calling `getenv`, and changes made by C code are visible to Emerge. Iteration is over a copied
snapshot and is stable across later mutations; lookup remains live. A failed libc mutation throws a catchable
`EnvironmentException`.

**`unique` classes** stand for a resource there is one of per process. Any code can declare one, which is how a
binding to a C library that keeps its state to itself says so:

```
export unique class LibUsb {
    private constructor {
        usb_init()
    }
    export fn devices(self: read _) -> Array<UsbDevice> { ... }
}

export fn openUsb(world: mut World) -> own LibUsb? = LibUsb.take(world)
```

* `unique` implies `token`. Only classes can be unique, and a unique class has no type parameters: there is one
  flag per class.
* The compiler adds a static function `take(world: mut World, <the parameters of the constructor>) -> own C?`.
  It constructs the instance on the first call and returns `null` on every later one. It has the visibility of
  the constructor.
* The constructor cannot be invoked in any other way, not even from inside the class.
* The flag is set when the constructor returns, so a constructor that throws leaves the instance obtainable. It
  is never reset: once the instance is destroyed, there is none for the rest of the process.
* `take` needs the root as `mut` because whether it succeeds depends on what happened in the process before, and
  because it takes the instance away from everybody else.

The tokens provided by each target's platform module are declared this way in the standard library, next to the rest
of their API: `emerge.std.io.StandardOut` and `StandardError` are unique classes that implement `PrintStream`,
`StandardIn` is one that implements `ByteSource`, `emerge.std.fs.FileSystem` is the root of the authority over files
(see [file-io.md](file-io.md)), and `emerge.std.process.ProcessEnvironment` grants access to the process environment.
Their methods forward to functions in the platform module's `emerge.platform.io`, `emerge.platform.fs`, and
`emerge.platform` packages, which take the token as a parameter: any code can call into `emerge.platform`, and without
the token those functions would grant the authority to whoever calls them.

**Factories** hand out authority that is harmless to duplicate. They are static functions on the token class
and take the root as `read`:

| token                                | obtained by                         | what takes it                                                                                              |
|--------------------------------------|-------------------------------------|------------------------------------------------------------------------------------------------------------|
| `emerge.platform.StackTraceCollector` | `StackTraceCollector.create(world)` | `collectStackTrace(collector, ...)`, `Throwable.getStackTrace(collector)`, `printTo(throwable, stream, collector)` |
| `emerge.core.AddressSpace`           | `AddressSpace.create(world)`        | `addressSpace.addressOf(value)`                                                                            |

Both are tokens because what they reveal is not a function of the program's values: where objects and code are
in memory, and who called the current function. Without the collector, a function could throw, catch, and behave
differently depending on its caller. `Throwable.setStackTrace` takes no token: it only writes into the throwable.

## Runtime special cases

Two things work without a token in the signature of the code that triggers them:

* `throw` collects the stack trace. That is no effect: the trace is written into the throwable, and reading it
  from there takes a `StackTraceCollector`.
* A panic prints the stack trace to standard error, and ends the process.

For these, the runtime holds two tokens per thread, ready before anything can throw or panic: a
`StackTraceCollector` and a stream to standard error. The backend keeps them in slots that are not emerge
globals, and passes them at the call sites the compiler generates. Emerge code cannot see the slots. The collector
owns the buffers the unwinder needs, allocated when the thread starts, so a panic can print its stack trace when
no memory is left.

`throw` invokes `emerge.core.unwind.fillStackTraceOnThrow(throwable)`, an intrinsic that is not exported. The
backend lends it the collector of the runtime: it calls `fillStackTraceUsing(throwable, collector)`, which
collects the trace and hands it to `Throwable.setStackTrace`, unless the throwable has one already.

Reference counting and allocation are not observable from emerge code and are not effects.

## The trust boundary

An `external(C)` function can do anything, and takes no token for it. Whoever declares one is responsible for
what it does, and for putting it behind a token where it has effects; a `unique` class is the tool for a library
with state of its own. `emerge.ffi.c` itself offers no way to observe an address without an `AddressSpace`.

In the standard library and the target-specific modules, one function is known to read state without a token:
`getErrno` in the libc module for Linux.

## Effects in conditions and annotations

Two checks reason about effects without function purity:

* A condition (`if`, `while`) that uses a token as `mut`, directly or through a field, gets the "mutation in
  condition" warning. A token used as `read`, or created inside the condition, does not.
  `#[Suppress(SideEffectInCondition)]` on the statement silences it, see [annotations.md](annotations.md).
* An annotation argument must be a compile-time constant. An invocation is one if its arguments are and the
  function is not `external`.

## Internal mutability

In `emerge.core`, with intrinsic implementations:

```
token class Cell<T> {
    get fn value(self: read _) -> T
    fn update(self: read _, value: T)
}
class Lazy<T : const Any?> {
    initializer: const LazyInitializer<T> = init
    get fn value(self: read _) -> T    // runs the initializer on the first call
}
interface LazyInitializer<T : const Any?> : const NonToken {
    fn computeValue(self: const _) -> T
}
```

**`Cell` is a token class,** and that is all it takes to contain it. What a cell holds is state that is not part
of the object holding the cell, shared by everyone with a reference to it; the reference is its key, like for any
other state. By rule 1 no cell is ever `const`, by rule 2 every class holding one is a token class and so never
`const` either, by rule 3 none hides behind a `NonToken`, and none is reachable from a global.

**`Lazy` is not a token class,** and not built on `Cell`: a class with a lazy member has to stay freezable and
assignable to `NonToken`. It can be, because the time of the first call does not show in the value: the value is
`const`, and the initializer captures only `const` data and no token: it is a `const` object of a class that is no
token. `LazyInitializer` stands in for a function type until there are closures (roadmap item 10); those need
function types that can say the same of what a closure captures.

If the initializer throws, the exception propagates and the next access runs it again. An initializer that
accesses the value it is computing is a panic.

## Known gaps

* Rule 6 is missing, as there are no closures yet.
* `take` is not thread-safe, and the flag is per thread in the LLVM backend, which does not matter as long as
  there is one thread (roadmap item 18).
* Anyone with a `mut` reference to a throwable can call `setStackTrace`, and so give it a trace that is not its own.
* A `StackTraceCollector` reveals where code is in memory, which overlaps with what `AddressSpace` stands for.
* The platform module supplied by the noop backend, which the frontend tests compile against, declares the tokens
  without implementations.

## Where it is implemented

| what                                                    | where                                                                                                         | diagnostic                                                             |
|---------------------------------------------------------|---------------------------------------------------------------------------------------------------------------|------------------------------------------------------------------------|
| `token`, `unique` on declarations                       | `parser/grammar/basetype.kt`, `ast/BaseTypeDeclaration.kt`                                                     |                                                                        |
| what a base type says (`isToken`, `isNonToken`), rule 5 | `binding/basetype/BoundBaseType.kt`, `BoundSupertypeList.kt`                                                   | `MissingTokenModifierDiagnostic`, `TokenInheritsNonTokenDiagnostic`    |
| what a type says (`mayBeToken`)                         | `BoundTypeReference` and its implementations                                                                  |                                                                        |
| rules 1, 3 and 4                                        | `TokenRule`, called from `unify` in `binding/type/RootResolvedTypeReference.kt`                                | `ValueNotAssignableDiagnostic`; `ConstTokenDiagnostic` for a written `const` |
| rules 1 and 3 for `is` and `as`, at runtime             | `mayBeToken` and `isSubtypeOf` in `stdlib/core/reflection/subtyping.em`; `ReflectionBaseType.isNonToken` from the typeinfo (`IrBaseType.isNonToken`) | `CastError` when the program runs                                      |
| rule 2                                                  | `binding/basetype/BoundBaseTypeMemberVariable.kt`                                                              | `MissingTokenModifierDiagnostic`                                       |
| `NonToken` where mutabilities combine                   | `BoundIntersectionTypeReference.ofComponents` and `flippedUnify`, `GenericTypeReference.instantiateAllParameters` |                                                                        |
| variables default to `mut`; constant globals            | `binding/BoundVariable.kt`                                                                                     | `MutableGlobalVariableDiagnostic`                                      |
| unique classes: `take` and the flag                     | `ast/UniqueClassCode.kt`                                                                                       | `IllegalUniqueDeclarationDiagnostic`, `UniqueClassConstructorInvocationDiagnostic` |
| the signature of `main`                                 | `binding/BoundTopLevelFunction.kt`                                                                             | `IllegalMainSignatureDiagnostic`                                       |
| `throw` filling the stack trace                         | `binding/expression/BoundThrowExpression.kt`, `stdlib/core/unwind/collectStackTrace.em`                        |                                                                        |
| entry point, runtime slots                              | `llvm-backend`: `linux/runtime.kt`, `intrinsics/EmergeLlvmContext.kt`, `intrinsics/exception.kt`               |                                                                        |
| names the compiler relies on                            | `EmergeConstants` in `common`                                                                                  |                                                                        |

Tests are in `frontend/src/test/kotlin/compiler/negative`: `TokenErrors.kt` (the rules, one group per rule),
`UniqueClassErrors.kt` (unique classes, `main`), `GlobalStateErrors.kt` (globals), `ConditionErrors.kt`.

The subtype relation with the token rules is checked over generated types in
`frontend/src/test/kotlin/compiler/binding/type`: `ExpectedSubtyping.kt` states the rules apart from the frontend,
`TypeSpaceTests` holds the frontend against them, and the program `subtypingspace` the check at runtime against the
frontend.

## Left for later

* Smart casts, and with them `if (t is Named)` on a token.
* `const T` being assignable to `NonToken` for a `T` that may be a token. It is true of every such value, but
  puts the mutability into the check of the base types.
* A debug print that needs no token.
* Implicit or context parameters, should passing references through many signatures turn out to be painful. They
  shorten the call sites and leave the signatures as they are.
* Callbacks from C that need a token: another exception at the trust boundary, for the day they are needed.
* `own` values crossing threads. It would need atomic reference counts for `const` objects shared with the
  sender. Until then tokens cannot cross threads, and a worker thread has no tokens. Per-thread tokens are a
  topic for when threads are added.
* Injecting tokens other than `World` from the platform module into `main` by parameter type, which could be added on
  top of `take`.

## Decided against

* **`Any` as the type of everything that is no token, with token types outside of it.** There is no type left
  that an `if` with a token in one branch could have, and `Any` would not take any value.
* **A token class that implements an interface without being a subtype of it,** which is what a token class
  implementing a non-token interface comes to. It makes two relations of subtyping, and needs exceptions for the
  receiver of a call, for the bounds of type parameters and for casts.
* **Interfaces that cannot be tokens unless they say so.** A token class could never implement an interface
  whose author did not think of it, and no adapter helps, as it could not hold the token. The other way around,
  the user of the interface helps themselves with `& NonToken`.
* **A `token T` that has to be asked for.** It follows the interfaces: `Array<Iterator<S32>>` would be rejected.
* **A `readconst` mutability as the mechanism.** It makes a token field read through a `const` reference useless,
  but `const` is still assignable to `read`, and through a `read` reference the same field is usable again.
* **`class X : mut Any` as the notation.** It reads like ordinary subtyping while most of its meaning would be
  extra rules, and it mirrors `: const Any`, which does something else.
* **Token operations that all take `mut`.** It would need none of the rules above, but it gives up the difference
  between observing and changing external state.
* **`effect` as a keyword for an interface-like declaration.** A decorator would state its use twice, and the
  word promises effect handlers.
* **Atoms as root tokens.** An atom is reachable by name from anywhere, which is the ambient authority tokens
  remove.
* **One bundle type passed to `main`.** Platform modules for different targets offer different tokens, and tokens
  handed out as `mut` fields could never be sent to another thread later.
* **`takeStandardOut(world)` and the like, one function per token provided by the platform module.** Libraries need
  obtain-once tokens too, so the mechanism is a language feature, `unique`.
* **Resetting the flag of a unique class when its instance is destroyed.** Whether `take` succeeds would then
  depend on when some other code dropped its reference.
* **A global cell for application state, opened with a token as the key.** The state is reachable exactly as
  widely as the key is held. Keyed on `World`, every user of the state needs the coarsest token there is. Keyed on
  a narrower token from the platform module, that token also grants access to unrelated state. Keyed on a type the
  application declares, the key has to be passed to every user, who could be passed the state instead. A token interface
  cannot be a key at all, as anyone can implement it.
* **Requiring every token class that does not grant root authority to have a token field,** so that tokens can only be
  derived.
  A token of any type could still be wrapped into a freshly constructed, `own` object of any token interface,
  and a print stream that writes to memory could not exist without a token.
* **A token parameter on `fillStackTrace` or `Throwable.setStackTrace`.** Writing a trace into a throwable
  reveals nothing; reading it does, so reading is what takes the collector.
