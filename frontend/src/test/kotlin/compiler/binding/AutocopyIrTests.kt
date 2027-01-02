package compiler.compiler.binding

import compiler.compiler.negative.moduleBackendIrAssumingNoErrors
import compiler.compiler.negative.shouldFind
import compiler.compiler.negative.shouldHaveNoDiagnostics
import compiler.compiler.negative.validateModule
import compiler.diagnostic.BorrowedVariableCapturedDiagnostic
import compiler.diagnostic.ConstClassMemberNotConstDiagnostic
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.RedundantMutabilityOnSupertypeDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrAssignmentStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrInvocationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrModule
import io.github.tmarsteel.emerge.backend.api.ir.IrNumericComparisonExpression
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class AutocopyIrTests : FreeSpec({
    "a rejected capture of a borrowed Autocopy argument inserts copy" {
        invocationsIn("""
            fn consume(capture value: UWord) {}
            fn test(borrow value: UWord) {
                consume(value)
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a rejected capture of a borrowed generic Autocopy value inserts copy" {
        val calls = invocationsIn("""
            fn consume<T : Autocopy>(capture value: T) -> T = value
            fn test<T : Autocopy>(borrow value: T) -> T {
                return consume(value)
            }
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "consume" } shouldBe 1
    }

    "a rejected capture of a borrowed Autocopy receiver inserts copy" {
        val calls = invocationsIn("""
            fn test(borrow value: UWord) {
                value.rangeToExclusive(10)
            }
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "rangeToExclusive" } shouldBe 1
    }

    "a shared index receiver capture inserts one copy and evaluates the index once" {
        val calls = invocationsIn("""
            class Box : Autocopy {
                value: UWord = init
                export override fn copy(self) -> Box = Box(self.value)
                export operator fn getAtIndex(capture self, borrow index: UWord) -> UWord = self.value + index
            }
            fn index() -> UWord = 0
            fn test(borrow value: Box) -> UWord = value[index()]
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "getAtIndex" } shouldBe 1
        calls.count { it == "index" } shouldBe 1
    }

    "a held modifying assignment receiver inserts one copy and evaluates the index once" {
        val calls = invocationsIn("""
            class Box : Autocopy {
                value: UWord = init
                export override fn copy(self) -> Box = Box(self.value)
                export operator fn getAtIndex(capture self, borrow index: UWord) -> UWord = self.value
                export operator fn setAtIndex(capture self, borrow index: UWord, borrow newValue: UWord) {}
            }
            fn index() -> UWord = 0
            fn test(borrow box: Box) {
                set box[index()] += 1
            }
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "getAtIndex" } shouldBe 1
        calls.count { it == "setAtIndex" } shouldBe 1
        calls.count { it == "index" } shouldBe 1
    }

    "a shared member receiver capture inserts copy" {
        val calls = invocationsIn("""
            interface AutoBox<T : mut Any> : Autocopy {
                operator fn getAtIndex(capture self, borrow index: UWord) -> UWord
            }
            class Holder<T : mut Any> {
                box: AutoBox<T> = init
            }
            fn test<T : mut Any>(holder: own Holder<T>) -> UWord = holder.box[0]
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "getAtIndex" } shouldBe 1
    }

    "a shared nested index receiver capture inserts copy" {
        val calls = invocationsIn("""
            interface AutoBox<T : mut Any> : Autocopy {
                operator fn getAtIndex(capture self, borrow index: UWord) -> UWord
            }
            fn test<T : mut Any>(values: own Array<AutoBox<T>>) -> UWord = values[0][0]
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "getAtIndex" } shouldBe 2
    }

    "autocopy preserves nothrow checks in the copied source" {
        validateModule("""
            interface AutoBox<T : mut Any> : Autocopy {
                export override nothrow fn copy(self) -> AutoBox<T>
                export nothrow operator fn getAtIndex(capture self, borrow index: UWord) -> UWord
            }
            nothrow fn test<T : mut Any>(values: own Array<AutoBox<T>>) -> UWord = values[0][0]
        """.trimIndent()).shouldFind<NothrowViolationDiagnostic>()
    }

    "autocopy checks nothrow on the inserted copy" {
        validateModule("""
            class Box : Autocopy {
                value: UWord = init
                export override fn copy(self) -> Box = Box(self.value)
                export nothrow operator fn getAtIndex(capture self, borrow index: UWord) -> UWord = self.value
            }
            nothrow fn test(borrow value: Box) -> UWord = value[0]
        """.trimIndent()).shouldFind<NothrowViolationDiagnostic>()
    }

    "a valid shared index receiver does not insert copy" {
        invocationsIn("""
            fn test(borrow value: String) -> U32 = value[0]
        """).count { it == "copy" } shouldBe 0
    }

    "a valid capture of an own Autocopy value does not insert copy" {
        invocationsIn("""
            fn consume(capture value: UWord) {}
            fn test() {
                value: own UWord = 7
                consume(value)
            }
        """).count { it == "copy" } shouldBe 0
    }

    "a valid read capture does not insert copy" {
        invocationsIn("""
            fn consume(capture value: read UWord) {}
            fn test() {
                value: own UWord = 7
                consume(value)
                consume(value)
            }
        """).count { it == "copy" } shouldBe 0
    }

    "a borrowed non-Autocopy value is still rejected" {
        validateModule("""
            class Box {
                var value: S32 = 0
            }
            fn consume(capture value: Box) {}
            fn test(borrow value: Box) {
                consume(value)
            }
        """.trimIndent()).shouldFind<BorrowedVariableCapturedDiagnostic>()
    }

    "a mutable Copyable range does not opt into autocopy" {
        validateModule("""
            import emerge.core.range.UWordRange
            fn consume(capture value: UWordRange) {}
            fn test(borrow value: UWordRange) {
                consume(value)
            }
        """.trimIndent()).shouldFind<BorrowedVariableCapturedDiagnostic>()
    }

    "returning a borrowed Autocopy value still requires an explicit copy" {
        validateModule("""
            fn test(borrow value: UWord) -> UWord {
                return value
            }
        """.trimIndent()).shouldFind<BorrowedVariableCapturedDiagnostic>()
    }

    "an explicit copy used for return is not duplicated" {
        invocationsIn("""
            fn test(borrow value: UWord) -> UWord {
                return value.copy()
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a local initializer captures a borrowed Autocopy value by copy" {
        invocationsIn("""
            fn test(borrow value: UWord) -> UWord {
                stored: UWord = value
                return stored
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a local assignment captures a borrowed Autocopy value by copy" {
        invocationsIn("""
            fn test(borrow value: UWord) {
                var stored: UWord = 0
                set stored = value
            }
        """).count { it == "copy" } shouldBe 1
    }

    "an array literal captures a borrowed Autocopy element by copy" {
        invocationsIn("""
            fn test(borrow value: UWord) -> own Array<UWord> {
                return [value]
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a member assignment captures a borrowed Autocopy value by copy" {
        invocationsIn("""
            class Holder {
                var value: UWord = init
            }
            fn test(borrow value: UWord, holder: mut Holder) {
                set holder.value = value
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a virtual member assignment captures a borrowed Autocopy value by copy" {
        invocationsIn("""
            class Holder {
                set fn value(self: mut _, capture newValue: UWord) {}
            }
            fn test(borrow value: UWord, holder: mut Holder) {
                set holder.value = value
            }
        """).count { it == "copy" } shouldBe 1
    }

    "an array assignment captures a borrowed Autocopy value by copy" {
        invocationsIn("""
            fn test(borrow value: UWord, values: mut Array<UWord>) {
                set values[0] = value
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a member capture that can change through the value inserts copy" {
        invocationsIn("""
            interface AutoBox<T : mut Any> : Autocopy {}
            class Holder<T : mut Any> {
                value: AutoBox<T> = init
            }
            fn consume<T : mut Any>(capture value: AutoBox<T>) {}
            fn test<T : mut Any>(holder: own Holder<T>) {
                consume(holder.value)
            }
        """).count { it == "copy" } shouldBe 1
    }

    "a const member capture keeps sharing the value" {
        invocationsIn("""
            class Holder {
                value: UWord = init
            }
            fn consume(capture value: UWord) {}
            fn test(holder: own Holder) {
                consume(holder.value)
            }
        """).count { it == "copy" } shouldBe 0
    }

    "a const array element capture keeps sharing the value" {
        invocationsIn("""
            fn consume(capture value: UWord) {}
            fn test(values: own Array<UWord>) {
                consume(values[0])
            }
        """).count { it == "copy" } shouldBe 0
    }

    "an array element capture that can change through the value inserts copy" {
        val calls = invocationsIn("""
            interface AutoBox<T : mut Any> : Autocopy {}
            fn consume<T : mut Any>(capture value: AutoBox<T>) {}
            fn index() -> UWord = 0
            fn test<T : mut Any>(values: own Array<AutoBox<T>>) {
                consume(values[index()])
            }
        """)
        calls.count { it == "copy" } shouldBe 1
        calls.count { it == "getAtIndex" } shouldBe 1
        calls.count { it == "index" } shouldBe 1
    }

    "a comparison initializer keeps its outer Bool expression" {
        val body = functionBodyIn("""
            fn test(borrow left: UWord, borrow right: UWord) -> Bool {
                result = left > right
                return result
            }
        """)
        val assignment = collectIr(body).filterIsInstance<IrAssignmentStatement>().single {
            (it.target as? IrAssignmentStatement.Target.Variable)?.declaration?.name == "result"
        }
        collectIr(assignment.value.declaration.value).filterIsInstance<IrNumericComparisonExpression>().count() shouldBe 1
    }

    "Autocopy carries constness to subtypes" {
        validateModule("""
            interface Number : Autocopy {}
            fn test<T : Number>(a: read T, b: mut T) {
                x: own T = a
                y: mut T = a
                z: own Number = b
            }
        """.trimIndent()).shouldHaveNoDiagnostics()
    }

    "explicit const on an Autocopy subtype is redundant" {
        validateModule("""
            interface Number : Autocopy {}
            interface Other : const Number {}
        """.trimIndent()).shouldFind<RedundantMutabilityOnSupertypeDiagnostic> {
            it.supertype.simpleName shouldBe "Number"
            it.reason shouldBe "Number is const already"
        }
    }

    "an Autocopy class cannot have a mutable member" {
        validateModule("""
            class Box {
                var value: S32 = 0
            }
            class Container : Autocopy {
                box: mut Box = init
                export override intrinsic fn copy(self) -> Container
            }
        """.trimIndent()).shouldFind<ConstClassMemberNotConstDiagnostic> {
            it.memberVariable.name.value shouldBe "box"
        }
    }
})

private fun functionBodyIn(code: String, functionName: String = "test"): IrCodeChunk {
    val validated = validateModule(code.trimIndent()).shouldHaveNoDiagnostics()
    val module: IrModule = validated.moduleBackendIrAssumingNoErrors()
    return module.packages.flatMap { it.functions }.flatMap { it.overloads }
        .single { it.canonicalName.simpleName == functionName }
        .body!!
}

private fun invocationsIn(code: String, functionName: String = "test"): List<String> {
    return collectIr(functionBodyIn(code, functionName)).filterIsInstance<IrInvocationExpression>()
        .map { it.function.canonicalName.simpleName }
}
