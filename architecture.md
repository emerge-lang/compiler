# Compiler Architecture

This document outlines the compilers architecture and its core algorithms.
See [platform-abstraction.md](platform-abstraction.md) for the distinction between hosts, targets, backends, and the
platform module.

The overall pipeline:

    source file ──lex()──> Array<Token> ──SourceFileRule.match()──> ASTSourceFile
        ──ASTSourceFile.bindTo(ModuleContext)──> bound entities ("SourceFile")
        ──SoftwareContext.doSemanticAnalysis()──> phase 1 → phase 2 → phase 3
        ──SoftwareContext.toBackendIr()──> IR (see backend-api)
        ──backend.emit(...)──> output code

## Lexer

Source files are split into tokens by the `lex` function in the `compiler.lexer`
package. It discards whitespace except for newlines: every newline becomes an
operator token, and a trailing newline plus an end-of-input token are appended to
every file. `//` comments are discarded as well. Lexing errors are reported into a
`Diagnosis` and lexing continues after them.

## Parser

Those tokens are then parsed into an abstract syntax tree (AST). This step
is performed by the code in the `compiler.parser` package:

The files in the `compiler.parser.grammar` package define the grammar of the
language with kotlin builders, e.g.:

```kotlin
val PackageDeclaration = sequence("package declaration") {
    keyword(Keyword.PACKAGE)

    ref(ModuleOrPackageName)

    operator(Operator.NEWLINE)
}
```

These builders put together a tree of `Rule`s that can be matched against an
`Array<Token>` starting at an index, yielding all possible matches. Once a match
is picked, the matched tokens are "post-processed": each rule can have an
`astTransformation` attached, which receives the matched tokens in a
`TransactionalSequence` and turns them into instances of the AST classes:

```kotlin
private val ModuleOrPackageName = ...
    .astTransformation { tokens ->
        val identifiers = ArrayList<String>()
        while (tokens.hasNext()) {
            identifiers.add((tokens.next()!! as IdentifierToken).value)
            tokens.next() // skip the dot, if there
        }
        AstPackageName(identifiers.toTypedArray())
    }
```

By the time the AST is fully constructed, there is one `ASTSourceFile` per source
file, holding:

* its `ASTPackageDeclaration` (exactly one, and it must be the first declaration
  in the file; the package must match the file's location in the directory tree)
* `AstImportDeclaration`s
* top-level `VariableDeclaration`s
* top-level `FunctionDeclaration`s
* base types: classes, interfaces and atoms (optionally qualified `token` or
  `unique`), with member variables, member functions, constructors and destructors
* `AstTypeAlias`es

Modules are not declared in source code; they come from the project configuration
and group packages. A module can only see the packages of the modules it explicitly
depends on, except that the `emerge.core`, `emerge.std` and `emerge.platform`
modules are always accessible.

## Putting the AST into context

Once the AST is constructed it has to be put into context. Every bit of AST needs
to know in what context it was declared. This context will be the one all semantic
analysis is based upon.
`CTContext` means compile-time context: it knows all available symbols, through
imports and explicit definition. Contexts in which the order of symbol declaration
is irrelevant are mutable (`MutableCTContext`); all others, in particular the
per-function contexts, are immutable. The context hierarchy is:

    SoftwareContext → ModuleContext → PackageContext → SourceFileRootContext → ExecutionScopedCTContext

All AST entities are bound via their `bindTo(context)` methods (e.g.
`ASTSourceFile.bindTo(context: ModuleContext)`), creating the corresponding
"Bound" entities in the `compiler.binding` package (e.g. `VariableDeclaration`
becomes `BoundVariable`). The differences are:

* the bound entity holds a reference to its `CTContext`
* the bound entity has accessors that can provide higher-level, type-checked
  information on the entity (e.g. a hard and reliable reference to the type
  of a variable).

## Semantic Analysis

The semantic analysis is split into multiple phases. All those phases are performed
by the bound AST entities: the `SemanticallyAnalyzable` interface declares one
method per phase, and `SoftwareContext.doSemanticAnalysis` invokes them in order on
all entities. As much as i hate it: this means that there is a set of methods on
the bound AST entities that have to be invoked in a particular order. Each entity
tracks its phase state in a `SeanHelper` (Sean is short for SEmantic ANalysis),
which enforces that order and memoizes what is done.

### Phase 1: Explicit type references

In this phase, all explicit type references on declarations (variables,
functions, class members) are linked to the corresponding bound AST entity.

Every single mention of a type in the source code is wrapped into its own
instance of `TypeReference`. For every time a type is mentioned in the program,
there is a corresponding instance of that class.
This phase resolves those references through `CTContext.resolveType`, which
resolves imports, type parameters and type aliases to the bound entity of the
type. The result is a `BoundTypeReference`; the common case,
`RootResolvedTypeReference`, holds the fully qualified name of the type as well
as a reference to the bound base type entity (e.g. a class or interface) and the
resolved type arguments.

### Phase 2: Type inference

In this phase, all implicit types are resolved. This includes the types of
literals, which are determined here: `a = 3` gives `a` the type `S32`, unless an
expected type (e.g. from a declared parameter type) says otherwise.

Heavy recursion is used to resolve chains:

    fn x() = 3
    fn y() = x() + 2
    fn z() = y() - 1

Here, the return type of `x()` is known from its body. When `z()` is to determine
its type it will ask the `BoundBinaryExpression` for its return type.
That expression will then ask the `BoundInvocationExpression` for its type.

`y()` goes through the same procedure and will finally deduce
its return type from the definition of `S32.plus`.

The type goes back up the recursion and the `BoundBinaryExpression` in `z()` will
deduce its return type from `S32.minus`.

A function with a full `{ }` body and no declared return type returns `read Unit`.

#### Type inference recursion

A cyclic type inference is a compile-time error:

    fn x() = y()
    fn y() = x()

Recursion is detected by `handleCyclicInvocation`, which tracks the stack frames
currently doing semantic analysis. If one of these situations is encountered, a
type deduction error is reported ("... the type inference is cyclic here. Specify
the type of one element explicitly.") and all types in the cyclic chain remain
`null`; no further semantic analysis is performed on their basis.

### Phase 3: Code

The semantic analysis of code requires knowledge about the elements in the
stackframe and about accessible global/top-level declarations.

Function bodies are bound along with their functions and go through all phases
like any other code. Everything that relies on full type information being
present runs in this phase: visibility checking, whether all paths of a function
return or throw, validation of the `main` signature, and checking that global
variables are `const`. (`when` exhaustiveness and the requirement that globals
be initialized are checked in phase 2 and phase 1, respectively.)

## Backend IR

After semantic analysis, every bound entity can emit its `toBackendIr()`
counterpart: plain data describing the program, defined in the `backend-api`
module (`IrSoftwareContext`, `IrModule`, `IrFunction`, ...). Expressions in that
IR are in SSA form; in particular, all reference counting information is
explicitly present as `IrCreateStrongReferenceStatement` /
`IrDropStrongReferenceStatement` nodes (see [refcounting optimizations.md](refcounting optimizations.md)).
The backend for the target selected by `--target` (e.g. the LLVM backend) turns
that IR into executable code.
