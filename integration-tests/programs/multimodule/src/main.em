package multimodule

import emerge.platform.StackTraceCollector
import emerge.platform.World
import emerge.std.coresupport.printTo
import emerge.std.io.PrintStream
import emerge.std.io.StandardOut
import shapes.boxOf
import shapes.Color as ColorChoice
import shapes.COMPUTED
import shapes.createNumbers
import shapes.favoriteColor
import shapes.Green
import shapes.isRed
import shapes.kindOf
import shapes.kindOfText
import shapes.Labeled
import shapes.LITERAL
import shapes.Named
import shapes.NegativeSizeException
import shapes.otherColor
import shapes.Rating
import shapes.Red
import shapes.Shape as ShapeBase
import shapes.Square
import shapes.UNIT_SQUARE
import shapes.weaklyRefer
import sizes.isBoxOfNumber
import sizes.isRectangle
import sizes.Rectangle as RectangleShape
import sizes.Sized
import sizes.squareOfSize as squareOfSizeChecked
import sizes.SUM as TOTAL_SIZE

class Point : ShapeBase & Sized {
    override fn area(self) -> S32 = 0
    override fn describe(self) -> String = "a point"
    override fn size(self) -> S32 = 0
}

fn show(stdout: mut PrintStream, what: String, result: Bool) {
    stdout.println(what + ": " + (if (result) "yes" else "no"))
}

fn describeAll(stdout: mut PrintStream, value: Any) {
    if value is ShapeBase {
        stdout.println("Shape: " + value.describe())
    }
    if value is Named {
        stdout.println("Named: " + value.name())
    }
    if value is Sized {
        stdout.println("Sized: " + value.size().toString())
    }
}

// exhaustive, as all the types behind the alias are known
#[Rating(LITERAL)]
fn nameOf(color: ColorChoice) -> String = when color {
    is Red -> "red"
    is Green -> "green"
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    describeAll(stdout, Square(3))
    describeAll(stdout, RectangleShape(2, 5))
    describeAll(stdout, Point())

    show(stdout, "Rectangle is Rectangle", isRectangle(RectangleShape(1, 1)))
    show(stdout, "Square is Rectangle", isRectangle(Square(1)))
    show(stdout, "Box<S32> is Box<S32>", isBoxOfNumber(boxOf::<S32>(1)))
    show(stdout, "Box<String> is Box<S32>", isBoxOfNumber(boxOf::<String>("1")))
    stdout.println(boxOf::<String>("boxed").content)

    show(stdout, "Red == favoriteColor()", Red == favoriteColor())
    show(stdout, "Green == favoriteColor()", Green == favoriteColor())
    show(stdout, "isRed(Red)", isRed(Red))
    show(stdout, "isRed(Green)", isRed(Green))

    stdout.println(nameOf(otherColor(Red)))
    stdout.println(nameOf(otherColor(Green)))

    labeled = Labeled("label", 7)
    stdout.println(labeled.describe())
    stdout.println(labeled.number.toString())

    stdout.println(kindOf(3))
    stdout.println(kindOfText())

    numbers = createNumbers()
    weakNumbers = weaklyRefer(numbers)
    stdout.println(weakNumbers.toStrongOrNull()!!.size.toString())
    weakTemporary = weaklyRefer([4, 5])
    show(stdout, "temporary array is gone", isNull(weakTemporary.toStrongOrNull()))
    stdout.println(numbers.size.toString())

    stdout.println(LITERAL.toString())
    stdout.println(COMPUTED.toString())
    stdout.println(TOTAL_SIZE.toString())
    stdout.println(UNIT_SQUARE.describe())

    try {
        squareOfSizeChecked(-1)
    } catch e {
        show(stdout, "caught a NegativeSizeException", e is NegativeSizeException)
        e.printTo(stdout, StackTraceCollector.create(world))
    }
}
