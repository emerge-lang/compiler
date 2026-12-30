# Annotations

An annotation is written `#[<expression>]` in front of what it annotates. The expression must evaluate to a constant
instance of an *annotation class*, i.e. a class (or atom) that is itself annotated with `emerge.core.Annotatable`:

```
import emerge.core.annotations.*

#[Annotatable([FunctionTarget, StatementTarget])]
class Note {
    text: String = init
}

#[Note("does nothing")]
fn foo() {}
```

The members of an annotation class must be immutable, and of a core scalar type, `String`, an atom, a union of
atoms or a `const Array` of these.

## Targets

`Annotatable` lists what the annotation can be put on, as atoms from `emerge.core.annotations`:

| Target                 | Applies to                                                         |
|------------------------|--------------------------------------------------------------------|
| `ClassTarget`          | classes                                                            |
| `InterfaceTarget`      | interfaces                                                         |
| `AtomTarget`           | atoms                                                              |
| `FunctionTarget`       | top-level and member functions                                     |
| `ConstructorTarget`    | constructors                                                       |
| `DestructorTarget`     | destructors                                                        |
| `MemberVariableTarget` | member variables                                                   |
| `GlobalVariableTarget` | top-level variables                                                |
| `ParameterTarget`      | function parameters                                                |
| `StatementTarget`      | statements in a block of code, including local variable declarations |

Putting an annotation anywhere else is an error. `Annotatable` itself can be put on classes and atoms; an atom
annotated with `Annotatable` works as a marker annotation: `#[Marker]`.

## Annotations the compiler interprets

The compiler reads the arguments of `Annotatable` and `Suppress`. They must therefore be written literally:
`Annotatable([<atom>, ...])` and `Suppress(<atom>)`; e.g. a variable or a function returning the annotation is an
error.

## Suppressing warnings

`emerge.core.annotations.Suppress` silences a warning in the annotated statement, function, global or member variable, including all code nested in it:

```
import emerge.core.annotations.*

token class Counter {
    var n: S32 = 0
}
fn tick(borrow c: mut Counter) -> Bool { ... }

fn run(borrow counter: mut Counter) {
    #[Suppress(SideEffectInCondition)]
    while tick(counter) {
    }
}
```

The warnings that can be suppressed are the atoms in `emerge.core.annotations.CompilerWarning`:

| Atom                    | Warning                                                                            |
|-------------------------|------------------------------------------------------------------------------------|
| `SideEffectInCondition` | the condition of an `if`, `while`, `do-while` or `when` branch mutates state       |
| `InferredExportedType`  | an exported function, global or member variable doesn't declare its type            |

`InferredExportedType` is about compatibility between versions of a library: when the type is inferred, a change to the
implementation can change it without anybody noticing. Code that uses the function or variable might not compile with the
next version then. A function with a `{}` body and without a return type always returns `Unit`, so there is no warning.

To suppress more than one warning, repeat the annotation. Errors cannot be suppressed.
