package shapes

import emerge.core.annotations.FunctionTarget

export interface Shape {
    export fn area(self) -> S32
    export fn describe(self) -> String
}

export class ShapeTrait : Shape {
    private _area: S32 = init

    export nothrow constructor {}

    export override fn area(self) -> S32 = self._area
    export override fn describe(self) -> String = "a shape with area " + self._area.toString()
}

export interface Named {
    export fn name(self) -> String
}

export class Square : Shape & Named {
    export side: S32 = init

    export constructor {
        mixin ShapeTrait(self.side * self.side)
    }

    export override fn name(self) -> String = "square"
}

export atom Red
export atom Green

export typealias Color = Red | Green
export fn otherColor(than: Color) -> Color = if (than is Red) Green else Red

export fn favoriteColor() -> Any = Red
export fn isRed(value: Any) -> Bool = Red == value

export class NegativeSizeException : Throwable {
    export nothrow constructor {
        mixin ThrowableTrait("the size is negative")
    }
}

export fn createSquare(side: S32) -> Square {
    if side < 0 {
        throw NegativeSizeException()
    }
    return Square(side)
}

export fn boxOf<T>(value: T) -> Box<T> = Box::<T>(value)

export class Box<T> {
    export content: T = init

    export nothrow constructor {}
}

export fn createNumbers() -> Array<S32> = [1, 2, 3]
export fn weaklyRefer(numbers: Array<S32>) -> Weak<Array<S32>> = Weak::<Array<S32>>(numbers)

#[Annotatable([FunctionTarget])]
export class Rating {
    export stars: S32 = init

    export nothrow constructor {}
}

// the constructor takes a value for the private member, which also comes first in memory
export class Labeled {
    private label: String = init
    export number: S32 = init

    export nothrow constructor {}

    export fn describe(self) -> String = self.label + " " + self.number.toString()
}

// these have the same mangled name. Other modules don't know about the private one, but have to call the right one
private fn kindOf<T : String>(value: T) -> String = "a text"
export fn kindOf<T : S32>(value: T) -> String = "a number"
export fn kindOfText() -> String = kindOf("")

// initialized by the loader
export LITERAL: S32 = 11
// initialized by code
export COMPUTED: S32 = twice(LITERAL)
export UNIT_SQUARE: Square = Square(1)

fn twice(n: S32) -> S32 = n * 2
