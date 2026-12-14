package compiler.compiler.negative

import compiler.diagnostic.Diagnostic
import compiler.diagnostic.ExplicitInferTypeWithArgumentsDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.TypeDeductionErrorDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe

class TypeInferenceErrors : FreeSpec({
    "cyclic inference in functions" {
        validateModule("""
            fn a() = b()
            fn b() = a()
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>(allowMultiple = true)
    }

    "cyclic inference in variables and functions (mixed)" {
        validateModule("""
            x = y
            y = a()
            fn a() = z
            z = x
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>()
    }

    "cannot infer for variable without initializer expression" {
        validateModule("""
            fn foo() {
                x: _
            }
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>()
    }

    "explicit inference type cannot have parameters" {
        validateModule("""
            class S<T> {}
            fn foo() {
                x: _<S32> = S()
            }
        """.trimIndent())
            .shouldFind<ExplicitInferTypeWithArgumentsDiagnostic>()
    }

    "bounds of type variables" - {
        val declarations = """
            interface A {}
            interface B : A {}
            interface C : A {}
            interface E {}
            class Box<T> {
                var value: T = init
            }
            fn pick<X>(a: X, b: X) -> X {
                return a
            }
            fn takeOne<X>(a: Box<in X>) {}
            fn takeTwo<X>(a: Box<in X>, b: Box<in X>) {}
        """.trimIndent()

        "the closest common supertype of an in-variant and an out-variant type argument" - {
            "is out read Any?" {
                validateModule(declarations + "\n" + """
                    fn f(p: Box<in B>, q: Box<out C>) -> Box<out read Any?> {
                        return pick(p, q)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reads as nothing closer than read Any?" {
                validateModule(declarations + "\n" + """
                    fn f(p: Box<in B>, q: Box<out C>) -> A {
                        return pick(p, q).value
                    }
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }
        }

        "the closest common supertype of a type parameter and Nothing of any mutability is the type parameter, as Nothing is const" {
            validateModule(declarations + "\n" + """
                fn f<T : const A>(t: T, n: mut Nothing) -> T {
                    return pick(t, n)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "an intersection as the upper bound" {
            validateModule(declarations + "\n" + """
                fn f(a: Box<in A & E>) {
                    takeOne(a)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "an intersection and a nullable type as upper bounds" {
            validateModule(declarations + "\n" + """
                fn f(a: Box<in A & E>, b: Box<in C?>) {
                    takeTwo(a, b)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "a variable an argument doesn't fit leads to no further errors" - {
        val box = """
            class Box {
                var v: S32 = 0
            }
        """.trimIndent()

        "for an own T" {
            val (_, diagnostics) = validateModule("""
                $box
                fn repeat<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)
                fn test(shared: mut Box) {
                    boxes: own Array<mut Box> = repeat(shared)
                }
            """.trimIndent())
            diagnostics.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldHaveSize(1)
            diagnostics.shouldFind<ValueNotAssignableDiagnostic> {
                it.sourceType.toString() shouldBe "mut testmodule.Box"
            }
        }

        "for a type argument" {
            val (_, diagnostics) = validateModule("""
                $box
                class Holder<T> {
                    value: T = init
                }
                fn unwrap<T>(h: read Holder<T>) -> read T = h.value
                fn test() {
                    x: read Box = unwrap("not a holder")
                }
            """.trimIndent())
            diagnostics.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldHaveSize(1)
        }
    }

    "explicit type arguments give the arguments their expected types" - {
        "a numeric literal" {
            validateModule("""
                fn id<T>(v: T) -> T = v
                fn test() {
                    x: S8 = id::<S8>(1)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "the numeric literals in an array literal" {
            validateModule("""
                fn repeat<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)
                fn test() {
                    a: own Array<Array<S8>> = repeat::<Array<S8>>([1, 2])
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }
})
