# Freezing and ownership

How an `own` object becomes `const`, so that `const` holds for the whole object graph: the invariant, the rules
that keep it, and where the compiler implements them.

## The invariant

A `const` object never changes, and neither does anything that is part of it. Nobody can observe a `const`
object in two different states.

```
class Box {
    var value: S32 = 0
}
class Container : const Any {
    box: Box = init
}
```

`Container` is a const class, so its members are `const`; `box` can only be initialized with a `const Box`.
A `mut Box` someone else holds on to would change while the container is observed as `const`.

## Owned and referred slots

Every slot, a member variable or an element of a generic structure (a type argument), either _owns_ the
object in it, or _refers_ to it:

```
class Document {
    title: mut StringBuilder = init       // owned, the default
    ref author: mut Person = init         // referred to
}

pages: mut Array<mut Page>                // the pages are owned by the array
readers: mut Array<ref mut Person>        // the persons are referred to
```

An owned object is part of the object graph of its holder:

* **reading** it gives it no more mutability than the reference to the holder has: a `mut` member read through
  a `read` reference is `read`, through a `const` one it is `const`. What is referred to keeps its type,
  whoever reads it.
* **freezing** the holder freezes it, too. What is referred to stays as it is: a `const Array<ref mut Person>`
  hands out `mut Person`s.
* **writing** into an owned slot of an `own` object takes an isolated value only, see below. A referred slot
  takes anything of its type.

A bare type parameter as a type argument has the ownership of what it is bound to: `ArrayList<X>` keeps its
elements in an `Array<X>`, and for an `ArrayList<ref mut Person>` that is an `Array<ref mut Person>`.

The ownership is part of the type. `Array<mut Box>` and `Array<ref mut Box>` are different types; an
`Array<out mut Box>` takes both, as owning the elements promises more than referring to them. For `const`
elements it makes no difference, `Array<const Box>` is `Array<ref const Box>`.

## Own and isolated values

An `own` reference is the only way to its object graph: nothing outside of the graph refers into it. Freezing
it is then safe, there is no one left who could change it. A value is _isolated_ if it can become part of an
own graph without breaking that: it is `const` throughout, or it is an `own` value that is handed over, which
ends its lifetime.

The compiler requires isolated values where they go into an owned slot of an own graph:

| where                                                        | what has to be isolated                                         |
|--------------------------------------------------------------|-----------------------------------------------------------------|
| constructors and intrinsic functions that return `own`       | the arguments for owned slots; otherwise the result is `mut`    |
| array literals                                               | the elements, for owned element types; otherwise the array is `mut` |
| `set obj.member = value` with `obj` own                      | `value`, for an owned member                                    |
| a call that gets an own object it can change                 | the other arguments, for owned slots: the function could store them there |

A value read out of an own graph can't be captured elsewhere while the graph lives on (it would be shared), unless
it was read from a referred slot.

## Freezing

An own value that is used as `const` freezes: the variable it was in can't be used afterwards, as anything but
`const`.

```
fn parse(text: String) -> const Document {
    doc: own Document = Document(...)
    doc.addPage(...)                      // build the tree in place, as deep as necessary
    return doc                            // and freeze it
}
```

A token is never frozen, see [tokens.md](tokens.md).

Generic code builds own graphs the same way: a `T` may be a shared reference, but an `own T` is handed over.
Elements that are `const` are isolated, too, in slots of a `const` type:

```
fn repeat<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)
fn repeatConst<T : const Any>(v: T) -> own Array<T> = Array.new::<T>(3, v)
```

A `const` value can't be passed for `own T`: an own reference can be used as `mut`, which would unfreeze it.

## Mutability parameters

Code that hands out what it owns reads it with the mutability of the reference it is reached through. A function
that should work for all of them takes a _mutability parameter_, written with a `^`:

```
class Holder<T> {
    value: T = init
    fn get<^m>(self: ^m _) -> ^m T = self.value
}

fn f(m: mut Holder<mut Box>, c: const Holder<mut Box>) {
    x: mut Box = m.get()                  // ^m is mut
    y: const Box = c.get()                // ^m is const
}
```

`^m` is inferred from the argument in its position; an `own` value binds it as `mut`. Within the function a
`^m` value is one of whatever `^m` is: it can be read, but not changed, and it is neither `mut` nor `const`.
`^m T` is a value of `T` read through a reference of mutability `^m`: the instance of `T` limited to `^m`, or `T`
itself where `T` is bound to a `ref` type argument.

Classes take mutability parameters, too. The ranges of the standard library refer to their collection with the
mutability it is iterated through:

```
class ArrayRange<^m, Element> : SizedRange<^m Element> & ... {
    ref array: ^m Array<Element> = init
    ...
}
```

`asRange` is generic over the mutability, so `foreach` over a `mut` collection gives `mut` elements, over a
`read` one `read` elements.

A member function overrides one with type parameters of its own by position. An override without type
parameters overrides one with mutability parameters if it fits all of them: `fn asRange(self) -> own S8Range`
overrides `fn asRange<^m>(capture self: ^m _) -> own InputRange<^m S8>`.

## Decorated members

A decorator has the mutability of what it decorates: a `mut` stream makes a `mut` decorator, a `const` one a
`const` decorator.

```
token class Counting : PrintStream {
    decorates inner: PrintStream = init
    ...
}
```

The constructor takes the decorated values with a mutability parameter, and gives the object that same mutability:
`Counting(stream)` is a `mut Counting` for a `mut PrintStream`. Reading a decorated member gives it the mutability
of the object it is read through, and writing one takes a value of that mutability.

## Casts

The runtime knows the mutability of the type arguments of an object, but not whether it owns what it holds. A
check or cast to an owned type argument of any mutability is fine: what the object owns is read through the
reference with no more mutability than that has, and it froze along with the object if that is `const`. A `ref` type
argument can't be checked unless it is `read` or `const`: `x as read Box<ref mut Dog>` would make a `mut Dog` of
what a frozen `Box<mut Dog>` owns.

## Compared to Pony

`own` is Pony's `iso` with the isolation weakened to what an object owns. For a reader who knows Pony's reference
capabilities:

| Pony                        | here                                                                 |
|-----------------------------|----------------------------------------------------------------------|
| `iso`                       | `own`                                                                  |
| `val`                       | `const`                                                                |
| `ref`                       | `mut`                                                                  |
| `box`                       | `read`                                                                 |
| `trn`, `tag`                | nothing                                                                |
| viewpoint adaptation        | reading an owned slot                                                  |
| `consume`                   | handing an `own` value over, which ends its lifetime                   |
| `recover val consume x`     | using an `own` value as `const`                                        |
| capability-polymorphic code | mutability parameters, `^m`                                            |

Where it differs:

* **A `ref` slot points out of the graph.** `iso` promises that nothing outside can reach _anything_ in the graph;
  `own` promises that only for what the graph owns. So `const` means "this object and everything it owns never
  changes", not "nothing reachable changes": a `const Array<ref mut Person>` hands out `mut Person`s. Pony has no
  such field - what survives a send is `val` or `tag`.
* **Isolation is checked where values flow in, not in a `recover` block.** There is no scope in which a graph is
  built from sendable values and lifted to `own` at the end; every site that stores into an owned slot requires an
  isolated value (see the table above), and a constructor that is handed something else gives back a `mut` object
  instead of an `own` one.
* **Freezing is implicit:** using the value as `const` freezes it, there is nothing to write. The variable is
  tracked as frozen from there on, and freezing in a loop is an error.
* **Nothing takes a value back out of a slot.** There is no destructive read (`x = consume y`), so an `own` value
  stored in a slot is never `own` again; see item 14 of the [roadmap](../roadmap.md).
* **No opaque capability.** Without `tag` there is no identity-only alias into a graph that is going to freeze;
  `Weak` is the library stand-in.
* **Tokens** ([tokens.md](tokens.md)) have no Pony counterpart: they never freeze, so what they are made of needn't
  be isolated. Much of the isolation checking carries an exemption for them.

## Where it is implemented

| rule                                         | where                                                                                  |
|----------------------------------------------|----------------------------------------------------------------------------------------|
| ownership of slots                           | `ast/type/SlotOwnership.kt`, `BoundTypeArgument.ownership`, `BoundBaseTypeMemberVariable.ownership` |
| reading through a holder                     | `BoundTypeReference.limitedThrough`, `BoundMemberVariableReadExpression`, `BoundInvocationExpression.limitedThroughReceiver` |
| isolation                                    | `binding/expression/isolation.kt`, `BoundInvocationExpression`, `BoundObjectMemberAssignmentStatement`, `BoundArrayLiteralExpression` |
| freezing                                     | `VariableLifetime` (the frozen state), `ValueUsage.freezes`                            |
| mutability parameters                        | `BoundTypeParameter.isMutabilityParameter`, `BoundTypeReference.mutabilityParameter`, `mutabilityCarrier` |
| decorated members                            | `BaseTypeDeclaration.bindConstructorAndMemberVariables`, `BoundClassConstructor.returnType` |
| casts                                        | `RootResolvedTypeReference.firstTypeArgumentNotCheckableAtRuntime`                     |

## Not covered yet

* A constructor call doesn't infer `ref` from the type it is assigned to: `h: own Holder<ref mut Box> =
  Holder(box)` needs `Holder::<ref mut Box>(box)`.
* A getter returning `T` from a `read` receiver has to be written with a mutability parameter; treating every
  `read` receiver as one implicitly would make `fn get(self) -> T` work as is.
* Moving owned elements: `Array.copy` copies references, so shifting the owned elements of an array within it
  shares them for a moment. An intrinsic that moves them would keep the array the only owner throughout.
* Runtime type information doesn't say which slots are owned, so casts to `ref mut` type arguments are rejected.
