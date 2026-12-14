package compiler.compiler.negative

import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should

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
