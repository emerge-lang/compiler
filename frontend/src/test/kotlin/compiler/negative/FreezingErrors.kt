package compiler.compiler.negative

import compiler.diagnostic.NotIsolatedArgumentDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.VariableUsedAfterLifetimeDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class FreezingErrors : FreeSpec({
    val box = """
        class Box {
            var value: S32 = 0
        }
    """.trimIndent()

    "a constructed object is own only if everything it was constructed from is isolated" - {
        "a shared mut value makes it mut" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: const Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a hint names the value that is not isolated" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: const Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic> {
                    it.message shouldBe "This is neither const throughout nor an own value that is handed over, so the result of Container is mut, not own."
                }
        }

        "no hint where the result needn't be own" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: mut Container = Container(shared)
                }
            """.trimIndent())
                .shouldNotFind<NotIsolatedArgumentDiagnostic>()
        }

        "a shared read value makes it mut" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn test(shared: read Box) {
                    obj: own Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "it can still be used as mut" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: mut Container = Container(shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a new value keeps it own" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test() {
                    obj: const Container = Container(Box())
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a const value keeps it own" {
            validateModule("""
                $box
                class Container {
                    box: const Box = init
                }
                fn test(b: const Box) {
                    obj: own Container = Container(b)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an own variable keeps it own, and ends its lifetime" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test() {
                    b: own Box = Box()
                    obj: const Container = Container(b)
                    set b.value = 3
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "b"
                }
        }

        "an own variable captured as read ends its lifetime" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn test() {
                    b: own Box = Box()
                    obj: const Container = Container(b)
                    set b.value = 3
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "b"
                }
        }

        "an own variable captured as read stays alive if the object needn't be isolated" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn keep(c: read Box) {}
                fn test() {
                    b: own Box = Box()
                    keep(b)
                    set b.value = 3
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "applies in generic code" {
            validateModule("""
                class Holder<T> {
                    value: T = init
                }
                fn holderOf<T>(v: T) -> own Holder<T> = Holder(v)
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "applies to intrinsic functions" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = Array.new::<mut Box>(1, shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "intrinsic functions with const arguments still give own values" {
            validateModule("""
                fn test() {
                    arr: own Array<S32> = Array.new::<S32>(1, 0)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "an array literal is own only if its elements are isolated" - {
        "shared elements make it mut" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = [shared]
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a hint names the element that is not isolated" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = [Box(), shared]
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic>()
        }

        "shared elements are fine in a mut array" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: mut Array<mut Box> = [shared]
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "new elements keep it own" {
            validateModule("""
                $box
                fn test() {
                    arr: const Array<mut Box> = [Box(), Box()]
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
