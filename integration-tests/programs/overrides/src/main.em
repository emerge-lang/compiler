package overrides

import emerge.core.range.Iterable
import emerge.core.range.S32Range
import emerge.core.reflection.typeOf
import emerge.platform.World
import emerge.std.io.PrintStream
import emerge.std.io.StandardOut

// overrides without the type parameters of the overridden function, invoked through an interface

interface Shape : Copyable {
    override fn copy(self) -> own Shape
    fn sides(self) -> S32
}

class Polygon : Shape {
    n: S32 = init

    override fn copy(self) -> own Polygon = Polygon(self.n)
    override fn sides(self) -> S32 = self.n
}

fn duplicate(s: Shape) -> own Shape = s.copy()

// the same for a mutability parameter
interface Numbers : Iterable<S32> {
    override fn asRange(self) -> own S32Range
}

class UpTo : Numbers {
    limit: S32 = init

    override fn asRange(self) -> own S32Range = S32Range(1, self.limit)
}

fn firstOf(n: Numbers) -> S32 = n.asRange().front

// the forwarding to a mixin is an invocation through the interface, too
class Decorated : Shape {
    constructor {
        mixin Polygon(5)
    }
}

// the type parameters correspond by position, the names don't matter
interface Describer {
    fn describe<A, B>(self) -> String
}

interface NamingDescriber : Describer {
    override fn describe<B, A>(self) -> String
}

class TypeDescriber : NamingDescriber {
    override fn describe<X, Y>(self) -> String = nameOf::<X>() + ", " + nameOf::<Y>()
}

fn nameOf<T>() -> String = typeOf::<T>().firstComponent().baseType.canonicalName

fn describeWith(d: NamingDescriber) -> String = d.describe::<S32, Bool>()

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    stdout.println(duplicate(Polygon(3)).sides().toString())
    stdout.println(firstOf(UpTo(7)).toString())
    stdout.println(duplicate(Decorated()).sides().toString())
    stdout.println(describeWith(TypeDescriber()))

    // the type arguments are reference counted
    var i: S32 = 0
    while i < 100 {
        s = duplicate(Polygon(i))
        r = firstOf(UpTo(i + 1))
        set i = i + 1
    }
    stdout.println("done")
}
