package compiler.compiler.negative

import compiler.diagnostic.MutabilityParameterMisuseDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should

class MutabilityParameterTests : FreeSpec({
    val box = """
        class Box {
            var value: S32 = 0
        }
    """.trimIndent()

    "a function with a mutability parameter" - {
        val identity = """
            $box
            fn identity<^m>(b: ^m Box) -> ^m Box = b
        """.trimIndent()

        "gives back the mutability it was given: mut" {
            validateModule("""
                $identity
                fn test(b: mut Box) {
                    x: mut Box = identity(b)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "gives back the mutability it was given: const" {
            validateModule("""
                $identity
                fn test(b: const Box) {
                    x: const Box = identity(b)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "gives back the mutability it was given: read is not mut" {
            validateModule("""
                $identity
                fn test(b: read Box) {
                    x: mut Box = identity(b)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "an own value is given as mut" {
            validateModule("""
                $identity
                fn test() {
                    x: mut Box = identity(Box())
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "the explicit mutability argument decides" {
            validateModule("""
                $identity
                fn test(b: mut Box) {
                    x: read Box = identity::<read>(b)
                    y: mut Box = identity::<read>(b)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }
    }

    "in the function, a value of a mutability parameter" - {
        "cannot be changed" {
            validateModule("""
                $box
                fn f<^m>(b: ^m Box) {
                    set b.value = 1
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "can be read" {
            validateModule("""
                $box
                fn f<^m>(b: ^m Box) -> S32 {
                    r: read Box = b
                    return r.value
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "is neither mut nor const" {
            validateModule("""
                $box
                fn f<^m>(b: ^m Box) -> mut Box = b
                fn g<^m>(b: ^m Box) -> const Box = b
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>(allowMultiple = true)
        }

        "is not of another mutability parameter" {
            validateModule("""
                $box
                fn f<^m, ^n>(b: ^m Box) -> ^n Box = b
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "can be an own value" {
            validateModule("""
                $box
                fn f<^m>(b: ^m Box) -> ^m Box = Box()
            """.trimIndent()) should haveNoDiagnostics()
        }

        "gives a mut member as of that mutability" {
            validateModule("""
                $box
                class Holder {
                    box: mut Box = init
                    fn boxOf<^m>(self: ^m _) -> ^m Box = self.box
                }
                fn test(h: mut Holder, c: const Holder) {
                    x: mut Box = h.boxOf()
                    y: const Box = c.boxOf()
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "gives a member of a type parameter as of that mutability" {
            validateModule("""
                $box
                class Holder<T> {
                    value: T = init
                    fn fetch<^m>(self: ^m _) -> ^m T = self.value
                }
                fn test(h: mut Holder<mut Box>) {
                    x: mut Box = h.fetch()
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "a class with a mutability parameter" - {
        val holder = """
            $box
            class Holder<^m> {
                box: ^m Box = init
            }
        """.trimIndent()

        "takes it from the value it is constructed from" {
            validateModule("""
                $holder
                fn test(b: mut Box) -> mut Box {
                    h: mut Holder<mut> = Holder(b)
                    return h.box
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "gives the member of that mutability" {
            validateModule("""
                $holder
                fn test(h: read Holder<const>) -> const Box = h.box
            """.trimIndent()) should haveNoDiagnostics()
        }

        "is a different type for another mutability" {
            validateModule("""
                $holder
                fn test(h: read Holder<const>) -> read Holder<mut> = h
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }
    }

    "misuse" - {
        "as a type" {
            validateModule("""
                fn f<^m>(x: m) {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }

        "a type as its argument" {
            validateModule("""
                $box
                class Holder<^m> {
                    box: ^m Box = init
                }
                fn f(h: Holder<Box>) {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }

        "a mutability as the argument of a type parameter" {
            validateModule("""
                fn f(a: Array<mut>) {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }

        "one that doesn't exist" {
            validateModule("""
                $box
                fn f(b: ^q Box) {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }

        "one that doesn't exist, on a type parameter" {
            validateModule("""
                fn f<T>(t: ^q T) {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }

        "with a variance" {
            validateModule("""
                fn f<in ^m>() {}
            """.trimIndent())
                .shouldFind<MutabilityParameterMisuseDiagnostic>()
        }
    }
})
