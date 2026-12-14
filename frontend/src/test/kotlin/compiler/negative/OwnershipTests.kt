package compiler.compiler.negative

import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class OwnershipTests : FreeSpec({
    val box = """
        class Box {
            var value: S32 = 0
        }
    """.trimIndent()

    "type arguments" - {
        "ref elements are not owned ones" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> read Array<mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "owned elements are not ref ones" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> read Array<ref mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "ref elements can be read as owned ones, which promises less" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> read Array<out mut Box> = a
            """.trimIndent()) should haveNoDiagnostics()
        }

        "owned elements cannot be read as ref ones" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> read Array<out ref mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "for const elements, the ownership makes no difference" {
            validateModule("""
                $box
                fn f(a: read Array<const Box>) -> read Array<ref const Box> = a
                fn g(a: read Array<ref const Box>) -> read Array<const Box> = a
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type parameter takes the ownership of what it is bound to" {
            validateModule("""
                $box
                class Holder<T> {
                    items: Array<T> = init
                }
                fn f(h: read Holder<ref mut Box>) -> read Array<ref mut Box> = h.items
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type parameter of a function is inferred from ref elements" {
            validateModule("""
                $box
                fn size<T>(a: read Array<T>) -> UWord = a.size
                fn f(a: read Array<ref mut Box>) -> UWord = size(a)
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an error message names the ownership" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) {
                    b: read Array<mut Box> = a
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }
    }

    "reading" - {
        val holders = """
            $box
            class Holder {
                owned: mut Box = init
                ref referred: mut Box = init
            }
        """.trimIndent()

        "an owned member through a read holder is read" {
            validateModule("""
                $holders
                fn f(h: read Holder) -> mut Box = h.owned
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "an owned member through a const holder is const" {
            validateModule("""
                $holders
                fn f(h: const Holder) -> const Box = h.owned
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a ref member keeps its mutability" {
            validateModule("""
                $holders
                fn f(h: read Holder) -> mut Box = h.referred
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an owned element through a read array is read" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> mut Box = a[0]
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "an owned element through a const array is const" {
            validateModule("""
                $box
                fn f(a: const Array<mut Box>) -> const Box = a[0]
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a ref element keeps its mutability" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> mut Box = a[0]
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an element of a type parameter through a read holder is no value of the parameter" {
            validateModule("""
                class Holder<T> {
                    value: T = init
                    fn peek(self) -> T = self.value
                }
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "a getter with a mutability parameter gives the element as read through the receiver" {
            validateModule("""
                $box
                class Holder<T> {
                    value: T = init
                    fn peek<^m>(self: ^m _) -> ^m T = self.value
                }
                fn f(m: mut Holder<mut Box>, c: const Holder<mut Box>) {
                    x: mut Box = m.peek()
                    y: const Box = c.peek()
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "iterating a collection gives the elements as read through it" {
            validateModule("""
                $box
                fn f(m: mut Array<mut Box>, r: read Array<mut Box>) {
                    mr: mut _ = m.asRange()
                    x: mut Box = mr.front()
                    rr: mut _ = r.asRange()
                    y: mut Box = rr.front()
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "read testmodule.Box"
                }
        }
    }

    "member variables" - {
        "can be declared ref" {
            validateModule("""
                $box
                class Holder {
                    ref box: mut Box = init
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
