package compiler.compiler.negative

import compiler.diagnostic.BorrowedVariableCapturedDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.VariableUsedAfterLifetimeDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class ArraySliceTests : FreeSpec({
    "slice keeps the mutability of the source" - {
        "read" {
            validateModule("""
                fn test(p: read Array<S32>) -> read Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "mut" {
            validateModule("""
                fn test(p: mut Array<S32>) -> mut Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "const" {
            validateModule("""
                fn test(p: const Array<S32>) -> const Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        // a type parameter is never bound to an own type, so the slice of an own array is mut, not
        // own; see roadmap item 14
        "own gives mut" {
            validateModule("""
                fn test() -> mut Array<S32> {
                    a: own _ = Array.new::<S32>(5, 0)
                    return a.slice(1, 2)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "own does not stay own" {
            validateModule("""
                fn test() -> own Array<S32> {
                    a: own _ = Array.new::<S32>(5, 0)
                    return a.slice(1, 2)
                }
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "variant element types" {
            validateModule("""
                fn test(p: mut Array<out S32>) -> mut Array<out S32> = p.sliceOrPanic(1, 2)
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "slice cannot widen the mutability" - {
        "read to mut" {
            validateModule("""
                fn test(p: read Array<S32>) -> mut Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "mut to const" {
            validateModule("""
                fn test(p: mut Array<S32>) -> const Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "element type" {
            validateModule("""
                fn test(p: read Array<out S32>) -> read Array<S32> = p.slice(1, 2)
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }
    }

    "slicing an own array ends its lifetime" {
        validateModule("""
            fn test() -> own Array<S32> {
                a: own _ = Array.new::<S32>(5, 0)
                s = a.slice(1, 2)
                return a
            }
        """.trimIndent())
            .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                it.variable.name.value shouldBe "a"
            }
    }

    "slicing an own array up to its size" {
        validateModule("""
            fn test() -> mut Array<S32> {
                a: own _ = Array.new::<S32>(5, 0)
                return a.sliceOrPanic(1, a.size)
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "slicing a borrowed array is a capture" {
        validateModule("""
            fn test(borrow p: read Array<S32>) -> UWord {
                s = p.slice(1, 2)
                return p.size + s.size
            }
        """.trimIndent())
            .shouldFind<BorrowedVariableCapturedDiagnostic>()
    }

    "slicing an owned read array keeps it usable" {
        validateModule("""
            fn test(p: read Array<S32>) -> UWord {
                s = p.slice(1, 2)
                return p.size + s.size
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "trimmed preserves the source type" - {
        "read" {
            validateModule("""
                fn test(p: read Array<S32>) -> read Array<S32> = p.trimmed()
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "mut" {
            validateModule("""
                fn test(p: mut Array<S32>) -> mut Array<S32> = p.trimmed()
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "const" {
            validateModule("""
                fn test(p: const Array<S32>) -> const Array<S32> = p.trimmed()
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "variant element types" {
            validateModule("""
                fn test(p: mut Array<out S32>) -> mut Array<out S32> = p.trimmed()
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "generic receiver" {
            validateModule("""
                fn test<A : read Array<out Any?>>(borrow p: A) -> A = p.trimmed()
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "trimmed cannot widen the source type" - {
        "read to mut" {
            validateModule("""
                fn test(p: read Array<S32>) -> mut Array<S32> = p.trimmed()
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "element type" {
            validateModule("""
                fn test(p: read Array<out S32>) -> read Array<S32> = p.trimmed()
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }
    }

    "trimming borrows the source" - {
        "owned source remains usable" {
            validateModule("""
                fn test() -> UWord {
                    a: own _ = Array.new::<S32>(5, 0)
                    t = a.trimmed()
                    return a.size + t.size
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "borrowed source is not captured" {
            validateModule("""
                fn test(borrow p: read Array<S32>) -> UWord {
                    t = p.trimmed()
                    return p.size + t.size
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }
})
