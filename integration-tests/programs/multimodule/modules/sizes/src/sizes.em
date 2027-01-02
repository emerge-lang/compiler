package sizes

import shapes.Box
import shapes.COMPUTED
import shapes.createSquare as createSquareWithSize
import shapes.Named
import shapes.Shape as ShapeBase
import shapes.ShapeTrait

export interface Sized {
    export fn size(self) -> S32
}

// implements interfaces of two modules, and inherits a function from the other one
export class Rectangle : ShapeBase & Named & Sized {
    export width: S32 = init
    export height: S32 = init

    export constructor {
        mixin ShapeTrait(self.width * self.height)
    }

    export override fn name(self) -> String = "rectangle"
    export override fn size(self) -> S32 = self.width + self.height
}

// depends on a variable of the other module
export SUM: S32 = COMPUTED + 100

export fn squareOfSize(size: S32) -> ShapeBase = createSquareWithSize(size)

export fn isRectangle(value: Any) -> Bool = value is Rectangle
export fn isBoxOfNumber(value: Any) -> Bool = value is Box<S32>
