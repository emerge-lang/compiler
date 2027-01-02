# My Dream Language

* influenced by: Kotlin, D, Rust, Groovy, TypeScript, Java, Jai, PHP

## Separating Software

Logically, declarations in Emerge are grouped into packages, just as in Java and Kotlin.
The smallest unit of sourcecode the emerge compiler looks is a directory-tree full of
`.em` files. This is called a `module`. A module is identified with a name just like a package.
It acts as a prefix for the packages in that module. So a module can only declare
elements inside its own namespace.
Each source-file must declare its package for clarity, but the package is pre-determined
by the module name and the location of the source-file in the directory structure,
just as in Java and Kotlin.

In the file `src/package/module1.em` these contents produce distinct results:

```
    package package.module1
    
    fn XY() -> S32 = 3 // FQN = package.module1.XY 
    
    // -> compiles
```
```
    package package.someOtherModule
    
    // ERROR: package declaration does not match the file location
```
```
    fn XY() -> S32 = 3

    package package.module1
    
    // ERROR: package declaration must be the first declaration in the source file
```

## Basics

    // single line comment; there are no other comment forms

One statement per line; there is no statement separator.

## Type System

* Statically typed
* All types first-class citizens as in Kotlin and Scala, no native/non-native differentiation
* `Any` as the common supertype, `Unit` instead of `void`, `Nothing` as the bottom-type

### Reasoning about mutability

#### Type mutabilities (inspired from D)

* no modifier => `read`
* `mut` (mutable)
* `const` (immutable)
* for composite types can be specified granularly: `mut Array<read Foo>`

Those are transitive as in D for what an object owns: a slot (a member variable or a type argument) owns its object unless it is declared `ref`, and an owned object is read with no more mutability than its holder and freezes along with it. `own` and mutability parameters (`^m`) are described in [docs/freezing.md](docs/freezing.md). See below for variable declaration and assignments to variables.

Values of modified types can be converted to an other type according to this table. The leftmost column shows the source type, the headings show the target type.

| \-          |  T  | read T | const T |
| ----------- | :-: | ------ | ------ |
| T           |  Y  | Y      | N      |
| read T      |  N  | Y      | N      |
| const T     |  N  | Y      | Y      |
| own T       |  Y  | Y      | Y      |

##### Syntax

Mutability modifiers can be prefixed to variable declarations to apply the
mutability to the inferred type (see below).

When declaring types elsewhere, these rules apply:

Prefixing a type with a modifier modifies the type:

    read Any
    
Each type argument carries its own mutability; an unmodified type argument is `read`,
regardless of the modifier on the parameterised type:

    mut Array<Any>
    // is equal to
    mut Array<read Any>
    
Type arguments can have their own modifiers specified:

    mut Array<mut Set<read Any>>

#### Void-Safety (from Kotlin)

Types are non-nullable by default. Postfix `?` denotes a nullable type, postfix `!` explicitly denotes a non-nullable one. Postfix `!!` converts a nullable
expression to a non-nullable one, panicking if the value is null.

### Type inference

Type inference as in Kotlin (or as in D with auto).

    var a = 5 // a is of type S32 as inferred from the assigned value
    set a = "Foo" // Error: a is of type S32, cannot assign String (String is not a subtype of S32)


### Variable Declaration

Stealing from the Vale language, non-writable variables are generally declared without a special keyword.
Assignment, being the operation far less common, takes a keyword instead. The type of a variable will be
inferred from its initializing expression, if the variable is immediately initialized at declaration.

    a = 5 // is inferred to be S32
	set a = 3 // Error: a is not re-assignable

	var b = "Foo"
    set b = "Hello" // OK

Types can be explicitly specified with a `:` after the variable name

    a: S32 = 5
    var b: String = "Foo"

`var`s have `mut` types by default, whereas non-re-assignable local and global variables have `const`
types by default. Member variables and parameters default to `read`. This can be
changed by specifying the mutability with the type:

    a: SomeType // is equivalent to
    a: const SomeType // but this is also valid:
    a: mut SomeType

    var b: SomeType // is equivalent to
    var b: mut SomeType // but this is also valid:
    var b: const SomeType

It is possible to use both explicit mutability and type inference on a variable declaration
by declaring the type to be `_`

    var a: const _ = SomeType() // re-assignable, but the value is const

This also applies to nullability:
    
    // infers, but keeps the type of the variable nullable. Handy if you assign null later on
    var x: _? = someExpression()

Full overview:

| re-assignable? | const          | read          | mut      | own          |
|----------------|--------------------|-------------------|--------------|--------------------|
| no             | a: T               | a: read T     | a: mut T | a: own T     |
| yes            | var a: const T | var a: read T | var a: T     | var a: own T |

Also, note that the re-assignability implies a mutability. The variable isn't forced to take that mutability, though,
as some wiggle room is necessary. E.g. `x: read T` and `y = x` are valid, and `y` will be `read T`, too.

Nullability is not affected by re-assignability. The Variable will always have the nullability as declared, or completely
inferred from the initializer.

| declared mutability | initializer mutability       | re-assignable? | variable type              |
|---------------------|------------------------------|----------------|----------------------------|
| _explicitly given_  | _irrelevant_                 | _irrelevant_   | _as declared_              |
| _unspecified_       | _explicitly known_           | _irrelevant_   | _identical to initializer_ |
| _unspecified_       | _no initializer / own_       | no             | `const T`              |
| _unspecified_       | _own_                  | yes            | `mut T`                |

#### Initialization of global variables

A variable declared at the top level of a file must have an initializer and cannot be re-assignable; its
type must be `const` throughout. Each thread has its own instance of every global variable.

The initializer of a global variable is evaluated once per thread, at the latest when the variable is first
accessed. So an initializer can use any other global variable, regardless of the file or module it is
declared in, also through the functions it invokes:

    // a.em
    a = computeFromB()
    fn computeFromB() = b + 1

    // b.em
    b = expensive()

All global variables are initialized before `main` runs, unless an initializer accesses one of them earlier:
the variables of a module after those of the modules it depends on, and the variables of a file in the order
of their declaration. The order among the files of a module is not specified, but it is the same every time the
same sources are compiled. The `emerge.core`, `emerge.std` and `emerge.platform` modules depend on each other, so
there is no such order among these three; they are all initialized before the modules of a project.

An initializer that needs the value of its own variable is an error. If the initializer names the variable, be
it through other global variables, the compiler reports it. If the cycle goes through a function, the
program panics when the variable is initialized. The program also panics if an initializer throws.

#### Why this syntax

Immutability should be the default. This includes non-reassignable variables. If you don't reassign
your variables often, why add a keyword to all declarations? Assignment (and mutability in extension)
is the edge case, so it gets the extra effort.

Notice how this makes the two most common cases, const + not-re-assignable and mut + re-assignable,
concise.

Lastly, this syntax removes a lot of tricky-to-deal-with left-recursion from the grammar.


## Functions

Functions are declared with the `fn` keyword. As in Kotlin, the `=` character can be used to declare
a function whose body is a single expression; its return type is then inferred:

    fn someFunction(paramName: ParamType) -> ReturnType = expression

A function can also have a full `{ }` body. A function without a declared return type returns `read Unit`.

Function types and function literals (lambdas, closures) are not implemented yet.

### Overloading functions

Emerge supports overloaded functions and methods, in the sense as used in Kotlin and Java:

    fn someFunction(paramName: ParamType) -> ReturnType = expression

    fn someFunction(paramNameOverloaded: ParamTypeOverloaded) -> ReturnType = expression

### Parameter modifiers

Parameters are declared like variables: they can be re-assignable when declared `var`, and the
mutability is declared on the type, where it defaults to `read`:

    fn someFun(valParam: Type) { }

    fn someFun(valParam: const Type) { }

In addition, parameters declare their ownership: `borrow` means the function only uses the reference
for the duration of the call (the default for the `self` receiver), `capture` means the function keeps
a reference (the default for all other parameters). This determines whether the reference is counted;
see [refcounting optimizations.md](refcounting optimizations.md).

### Autocopy

`Copyable` declares the explicit `copy()` operation. `Autocopy : const Copyable` marks const values for which copying
and sharing are observationally equivalent. Mutable `Copyable` types do not implement `Autocopy`.

When a direct variable reference, member read, or index access of an `Autocopy` type would be rejected on entering a
capture slot, the compiler inserts `copy()`. This covers capture parameters and receivers, local initializers and
assignments, member and array assignments, and array literal elements. If the capture is valid, the reference is
shared and no copy is inserted; in particular, valid read and const captures keep sharing.

Returns, throws, and mixins never autocopy. Use an explicit `copy()` when one of those operations needs an independent
value.

## More Syntax

The general syntax is a mix of Kotlin and D, with some syntax-sugar from groovy.

### Control Structures return values

    a = try {
		doSomethingRiskyAndReturnAValue()
    }
    catch e {
        // handle; return a value from here or quit the scope
    }

    a = if (foo) 3 else 5 // no ternary operator

#### Errors are not caught

`catch` handles only throwables that do not implement `emerge.core.Error`. An `Error` (e.g. an
`ArrayIndexOutOfBoundsError`) passes through every `catch` and keeps propagating, so a `try`/`catch` cannot make
code `nothrow`. To make a throwable catchable, implement `Throwable` instead of `Error`:

    class ParseException : Throwable {
        constructor {
            mixin ThrowableTrait("could not parse")
        }
    }

### Safe access operator

Nullable fields of data structures can safely be traversed with the `?.` operator:

	someObj: SomeType = ...
    a: String? = someObj.someValue?.someString

If any of the fields postfixed with `?.` are null, the entire expression becomes nullable.

Likewise, elements can be postfixed with `!!`; the expression stays non-nullable but panics if the value is null:

    someObj: SomeType = ...
    a: String = someObj.someValue!!.someString

### Elvis Operator

    a = nullableExpression ?: nonNullableExpression
    b = nullableExpression ?: throw NumberFormatException()

### Operator Precedence

This section defines operator precedence. All operators on one line have an equal precedence
and are evaluated left to right.  
The operators are listed with descending precedence.

```
. ?.
!! [] as as? is
* /
+ -
&
xor
|
..< ..=
== != > < >= <= in
not
and
or
?:
```

#### `and` and `or`

`and` and `or` take `Bool` operands and cannot be overloaded. They short-circuit: the right-hand side is only evaluated
if the left-hand side doesn't decide the result already (`false and x` is `false`, `true or x` is `true`). Hence, the
right-hand side can rely on what the left-hand side implies, e.g. `not isNull(v) and v.p == ""`.

Because side effects that happen only sometimes are hard to track down, the compiler warns about side effects in the
right-hand side. Throwing doesn't count, as the stack trace pinpoints where it happened. `&` and `|` on `Bool` always
evaluate both sides; they are the way to go where the side effect is intended:

    valid = check(a) & check(b) // both checks run, e.g. to report all errors

## Function modifiers and effects

There is one function modifier that restricts behaviour:

* `nothrow`: The function must not throw exceptions. If it invokes functions that are not modified with `nothrow`, the exceptions must be caught.
  Running out of memory is not an exception, it is a panic, so allocating is allowed in `nothrow` code. Constructors can be `nothrow`, too. A class without an explicit `constructor` gets a `nothrow` default constructor, which means its member initializers must not throw; an explicit `constructor` without `nothrow` may throw.

There are no modifiers for effects (no `pure`, `read` or `mut` on a function). There is no state that every function
can reach: top-level variables are constants. What a function can read or change is what its parameters give it, and
the mutability of a parameter says which of the two:

    fn log(borrow out: mut PrintStream, message: String)    // writes to the stream
    fn current(borrow clock: read Clock) -> Instant         // reads the clock
    fn length(text: String) -> UWord                        // same input => same output

State outside of the program (standard output, the clock, where objects are in memory) is reached through _tokens_:
objects of a `token class`. A token cannot be made `const` and cannot be forgotten in a type that is no token, so a
signature without a token parameter says that the function has no effect on the outside. The platform module hands
the root token `emerge.platform.World` and the command-line arguments to `main` when its signature declares them,
selected by exact parameter type and in any order; a `unique class` such as `emerge.std.io.StandardOut` hands out its
one instance through `take(world)`. See [docs/tokens.md](docs/tokens.md) for the rules and the accepted `main` signatures.

    fn main(world: mut World) {
        out = StandardOut.take(world)!!
        out.println("Hello, World!")
    }

## Data structures

Emerge has classes, interfaces and atoms. The syntax is more traditional like in D or Java (and less like
in Kotlin). A class implements interfaces; there is no class-to-class inheritance (see below). A class has
at most one constructor, which takes no parameter list and has no `super`; it is plain code that runs on
the freshly allocated object:

    class MyClass : ImplementedInterface & AnotherInterface {
        constructor {
            mixin SomeMixin()
        }
    }

The arguments of a class instantiation are generated from the member variables declared with `= init`:

    class Box {
        content: String = init
    }

    box = Box("hello")

A class without an explicit constructor gets a `nothrow` default constructor, which means the initializers
of its member variables must not throw.

A member function declares the mutability of its receiver on its `self` parameter (`fn f(self: mut _)`,
`self: read _` or `self: const _`); it can only be invoked on references that are at least that mutable.
A member function without a `self` parameter is static.

An atom is a type of which the compiler creates exactly one instance; `Unit` is an atom, and unions of
atoms under a `typealias` serve as enums. Atoms have no state and, like string literals, are not reference
counted.

### Visibility  Modifiers

Emerge distinguishes between visibility within the same codebase
and outside code. Elements can be visible throughout an entire codebase but not
to code that lives in other code bases. The goal of this is to enable more 
optimization: this distinction reduces the number of symbols exposed to other 
code (e.g. in a dll/so). That means less ABI contracts have to be upheld. The code
that need not comply to an ABI contract can be further optimized, violating the 
ABI contract. An example case: There is an interface in the application that
is visible to all other code in the application but not to outside code. When
there is only one implementation for this interface in the codebase, the compiler
can treat the code as if the interface does not exist and the implementation was 
declared as final (no subclasses allowed).

|Modifier      | Visibility                              |
|--------------|-----------------------------------------|
|`(omitted)`   | the same module                         |
|`private`     | the same source file                    |
|`module`      | the same module                         |
|`package`     | the same package                        |
|`package(p)`  | the package `p` and its subpackages     |
|`export`      | everywhere, also from other codebases  |

If a modifier is omitted, the visibility defaults to `module`.

---

Although applicable, `public` was deliberately not used. This avoids conflicts between
the semantics users might know from other languages. E.g. public in Kotlin/Java means
something else than in D. This wording does not collide with any of the languages this
one draws inspiration from.


### Interfaces

Interfaces declare member functions and member variables without implementing them; a class that
implements an interface must implement all its member functions. There are no default implementations
on interfaces and no abstract classes.

    interface IntfA {
        fn foo(self) -> S32
    }

An interface can also be implemented piecemeal by mixing in a class that provides some of the
member functions; see [docs/inheritance.md](docs/inheritance.md).


### Inheritance

Classes cannot inherit from other classes. A class declares its supertype after the `:`, as a single
type: an interface, or an intersection (`&`) of interfaces. Interfaces can inherit from
many other interfaces.

    class MyClass : Printable & Equatable<MyClass> {}

Diamond problems have to be resolved by the programmer, with mixins and `override`
(see [docs/inheritance.md](docs/inheritance.md)).

As in Kotlin, overridden methods must be marked with the `override` modifier.


### Delegation / Decorators

The `alias this` syntax from D is deliberately not used. Instead, a member variable can be declared
`decorates`: all member functions of the decorated member's type can then be invoked on the decorator,
and the decorator has the mutability of what it decorates
(see [docs/freezing.md](docs/freezing.md)).

    class Wrapper {
        decorates nested: PrintStream = init
    }

The decorated member must have a `read` type and be initialized by the constructor (declared `= init`).

### Operator overloading

Operators are rewritten to invocations of functions with the `operator` modifier, so declaring such a function
overloads the operator. Dispatch is the same as if the function was invoked directly:

    class Vector {
        x: S32 = init
        y: S32 = init

        operator fn plus(self, other: Vector) -> Vector = Vector(self.x + other.x, self.y + other.y)
        operator fn times(self, factor: S32) -> Vector = Vector(self.x * factor, self.y * factor)
    }

    a = Vector(1, 2) + Vector(3, 4) // a = Vector(1, 2).plus(Vector(3, 4))
    b = a * 2                       // b = a.times(2)

|source        |function          |is rewritten to                  |
|--------------|------------------|---------------------------------|
|`a + b`       |`plus`            |`a.plus(b)`                      |
|`a - b`       |`minus`           |`a.minus(b)`                     |
|`a * b`       |`times`           |`a.times(b)`                     |
|`a / b`       |`divideBy`        |`a.divideBy(b)`                  |
|`a & b`       |`bitwiseAnd`      |`a.bitwiseAnd(b)`                |
|`a \| b`      |`bitwiseOr`       |`a.bitwiseOr(b)`                 |
|`a xor b`     |`xor`             |`` a.`xor`(b) ``                 |
|`a == b`      |`equals`          |`a.equals(b)`                    |
|`a != b`      |`equals`          |`not a.equals(b)`                |
|`a < b`       |`compareTo`       |`a.compareTo(b) < 0`, same for `<=`, `>`, `>=`|
|`a in b`      |`contains`        |`b.contains(a)`                   |
|`a ..< b`     |`rangeToExclusive`|`a.rangeToExclusive(b)`          |
|`a ..= b`     |`rangeToInclusive`|`a.rangeToInclusive(b)`          |
|`-a`          |`unaryMinus`      |`a.unaryMinus()`                 |
|`not a`       |`bitwiseNot`      |`a.bitwiseNot()`                 |
|`a[i]`        |`getAtIndex`      |`a.getAtIndex(i)`                |
|`a[i..<j]`    |`slice`           |`a.slice(i..<j)`                 |
|`set a[i] = b`|`setAtIndex`      |`a.setAtIndex(i, b)`             |

Modifying assignments use the same functions, or ones that change the target in place:

|source        |in-place function   |is otherwise the same as|
|--------------|--------------------|------------------------|
|`set t += v`  |`addToSelf`         |`set t = t + v`         |
|`set t -= v`  |`subtractFromSelf`  |`set t = t - v`         |
|`set t *= v`  |`multiplySelfBy`    |`set t = t * v`         |
|`set t /= v`  |`divideSelfBy`      |`set t = t / v`         |
|`set t &= v`  |`bitwiseAndSelfWith`|`set t = t & v`         |
|`set t \|= v` |`bitwiseOrSelfWith` |`set t = t \| v`        |

* All of `v` is the operand: `set x *= a + b` is `set x = x * (a + b)`.
* The expressions in the target are evaluated only once: in `set a[f()] += 3`, that goes for both `a` and `f()`. They
  are evaluated first, then the current value of the target, then the operand.
* `set o?.m += v` does nothing if `o` is null, `v` isn't evaluated either.
* If there is an in-place function that takes the operand, it is always the one to be invoked, even if there is e.g. a
  `plus`, too. Nothing is assigned then, so the target needn't be a `var`, and neither `setAtIndex` nor a setter is
  invoked:

      class Counter {
          var n: S32 = 0
          operator fn addToSelf(self: mut _, operand: S32) {
              set self.n += operand
          }
      }

      c: mut _ = Counter()
      set c += 2 // c.addToSelf(2)

* The mutability of the target has no influence on that choice. If there is an `addToSelf` and the target is `read` or
  `const`, `+=` is an error. `set t = t + v` still works.
* There is one exception: if the current value is given by a getter or `getAtIndex` with a return type that is `own`, it
  is a new object, and changes to it would be lost. Then, the result of `plus` is assigned.

Declaring `compareTo` for `Comparable<T>` makes a type usable with everything that works on ordered values, e.g.
`a.coerceAtLeast(b)` and `a.coerceIn(b..=c)`.

These operators are built into the language and cannot be overloaded, because the type checker relies on what they
do: `and`, `or` (see above), `?:`, `?.`, `!!`, `is`, `as`, `as?`.

On `Bool`, `bitwiseAnd`, `bitwiseOr` and `bitwiseNot` are the logical operations; unlike `and` and `or`, `&` and `|`
always evaluate both operands.

Operations that are needed only rarely have no operator symbol, so that a reader doesn't have to know e.g. `>>` from
`>>>`; they are invoked by name: `rem`, `bitShiftLeft`, `logicalBitShiftRight` and `arithmeticBitShiftRight`.
