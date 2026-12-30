# Optimizations to Reference Counting

The general rules for reference counting are documented in the KDoc of the `Ir*` interfaces in the
`backend-api` module.

The foundation of the optimizations are three things:

1. The fact that no heap object can be shared between threads, so data races need not be considered
2. This rule for reference counting:
   > Returning a reference from a function call counts as creating a reference. On return, the refcounter
   > must reflect the reference the returning function has on its stack. The caller must decrement the refcounter
   > immediately when discarding the value, or possibly later when the reference goes out of scope.
3. The ownership of parameters, declared in the function signature: a `borrow` parameter is not reference
   counted at all, a `capture` parameter is incremented on entry and dropped when the function completes.
   The default receiver `self` is borrowed, all other parameters default to captured.

Importantly, constructors count as functions. Newly created heap objects always start their life with a refcount
of `1`.

## References on the stack

Newly created objects always have their first reference on the stack of the code that called the constructor.
Incrementing the refcount after a constructor invocation would be incorrect and can be avoided: the result
of an invocation (constructors included) is already reference counted, so assigning it to a variable or
temporary does not increment again.

A value is _anchored_ when the stack-oriented RAII rules make sure that its reference count is always at least
1: function parameters are anchored (for borrowed ones, the caller does the anchoring), and so are variables.
Reading an anchored value needs no increment. When a local variable goes out of scope, a drop is performed
(decrement, plus finalization and deallocation iff the counter reaches `0`) as deferred code at the end of the
scope; that deferred code also runs when the function returns early. Re-assigning a variable additionally drops
the previous value.

### Parameters that are only borrowed

When a function only borrows a parameter (does not create references on the heap to the parameter itself),
it declares it `borrow`, and no refcounting happens for it at all: neither on entry nor on exit. Whether the
callee creates heap references to the parameter is declared in the signature, not analyzed by the compiler.

### Return values

Stack-local variables that, at any point in the function body get assigned the return value of a function call,
need to be properly refcounted. After all, the function could have returned a reference obtained from the heap.
On assignment, no ref counting is needed because the increment-on-return rule accounts for it. Though, when that
variable goes out of scope, a proper drop of the variable needs to be performed (decrement plus deallocation iff
counter is `0`).

### Returning a parameter

This scenario might seem a bit tricky:

    fn a(p1: Foo, p2: Foo) -> Foo {
        if randomBool() {
            return p1
        } else {
            return p2
        }
    }

However, given all of the above, it works out just fine: this is handled 100% regularly as any other return
according to the refcounting rules; the count must be incremented by `1`, because reading a parameter does not
yield a counted reference. The parameters themselves are counted (or not) as usual, according to their
declared ownership.


## Temporary Values, SSA output of the frontend

When expressions are nested into each other, e.g. `foo(bar(), 3 + 4 + x)`, temporary values need to be created.
As far as reference counting is concerned, these are treated exactly as if they were stack-local variables.
In the IR, every compound expression references temporaries for its nested parts: `IrCreateTemporaryValue`
creates one, `IrTemporaryValueReference` reads it. This makes expressions in the IR SSA: an
`IrAssignmentStatement` assigns a simple `IrTemporaryValueReference`, not an arbitrarily nested expression.

The frontend implements all the logic to figure out when reference counting is needed, including optimizations
to reduce that noise. It communicates the result unambiguously to emerge backends, as `IrCreateStrongReferenceStatement`
and `IrDropStrongReferenceStatement` nodes; the backend only lowers these and does no analysis of its own.
  * **!! Attention** reference counting information is also emitted for integral/primitive types. Treating
    these as non-heap-allocated data is a pure backend optimization, the frontend musn't care!

## Values used as another type

The frontend decides who owns a value, the backend decides how a value is represented. These two meet where a value is
used as one of another type: a different representation can be a different object, e.g. the backend may have to box a
`S32` that is used as an `Any`. The frontend doesn't know when that happens, so this rule applies to all types that
differ in more than their mutability:

> Converting a value to another type may create an object. So the value is owned before the conversion, and the
> conversion moves that ownership to the converted value.

In the IR that is `IrConvertOwnedValueExpression`. The frontend emits it where an expression evaluates to the result of
a nested one as another type: the branches of `if` and `try`, `when`, `?:`, `!!`, casts and `?.`. There, the frontend is
the only one to know when the result isn't needed anymore. For assignments, return values and the arguments of invocations
the backend knows on its own what to convert and when to release it.

This costs some unneeded reference counting: `if b dog else cat` as an `Animal` is counted, though no object is created.
