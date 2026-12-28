package compiler.compiler

import compiler.compiler.negative.shouldFind
import compiler.compiler.negative.shouldHaveNoDiagnostics
import compiler.compiler.negative.validateModule
import compiler.diagnostic.UseOfUninitializedClassMemberVariableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.shouldBe

class OtherRegressions : FreeSpec({
    "generics" - {
        "long inference chains" {
            validateModule("""
                class Layer0<T0> {}
                class Layer1<T1> {
                    f1: Layer0<T1> = init
                }
                class Layer2<T2> {
                    f2: Layer1<T2> = init
                }
                class Layer3<T3> {
                    f3: Layer2<T3> = init
                }
                class Layer4<T4> {
                    f4: Layer3<T4> = init
                }
                fn step0<S0>(p: Layer0<S0>) {}
                fn step1<S1>(p: Layer1<S1>) {
                    step0(p.f1)
                }
                fn step2<S2>(p: Layer2<S2>) {
                    step1(p.f2)
                }
                fn step3<S3>(p: Layer3<S3>) {
                    step2(p.f3)
                }
                fn step4<S4>(p: Layer4<S4>) {
                    step3(p.f4)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "inference chain with nullability" {
            validateModule("""
                class Container<T> {
                    f: T? = init
                }
                fn triggerStep1<Y>(p: Container<Y>) {
                    triggerStep2(p.f)
                }
                fn triggerStep2<X>(p: X) {}
            """.trimIndent())
                .second
                .shouldBeEmpty()
        }

        "variable of a type parameter type with an initializer keeps the mutability of the bound" - {
            "reassignable member variable, nullable" {
                validateModule("""
                    class K<T : const Any?> {
                        var kept: T? = null
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable member variable, mut bound" {
                validateModule("""
                    class K<T : mut Any?> {
                        var kept: T? = null
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable member variable initialized from another member" {
                validateModule("""
                    class K<T : const Any?> {
                        var first: T = init
                        var second: T? = self.first
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable local variable" {
                validateModule("""
                    fn test<T : const Any?>(p: T) -> T {
                        var kept: T = p
                        return kept
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "variable of an intersection with a type parameter keeps the mutability of the bound" - {
            "local variable, const bound" {
                validateModule("""
                    interface Named {}
                    fn test<T : const Any>(p: T & Named) -> T & Named {
                        kept: T & Named = p
                        return kept
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable local variable, mut bound" {
                validateModule("""
                    interface Named {}
                    fn test<T : mut Any>(p: T & Named) -> T & Named {
                        var kept: T & Named = p
                        return kept
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable member variable" {
                validateModule("""
                    interface Named {}
                    class K<T : const Any> {
                        var first: T & Named = init
                        var second: T & Named = self.first
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reassignable member variable, nullable" {
                validateModule("""
                    interface Named {}
                    class K<T : mut Any> {
                        var kept: T? & Named? = null
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "type variable in the arguments of a subtype that is an assignee" {
            // the in-variance makes MyLst<T> the assignee of Lst<S32>, with T under inference;
            // instantiating its supertype must keep T, so that the unification can infer it
            validateModule("""
                interface Lst<T> {}
                class MyLst<T> : Lst<T> {}
                class Consumer<T> {}
                fn f<T>(c: Consumer<in MyLst<T>>, v: T) {}
                fn test(c: Consumer<in Lst<S32>>) {
                    f(c, 3)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "diamond inheritance" - {
        "does not produce invocation ambiguity" {
            validateModule("""
                interface A {
                    fn foo(self)
                }
                interface B : A {}
                interface C : A {}
                interface D : B & C {}
                
                fn trigger(p: D) {
                    p.foo()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "member var initializers can reference self (github issue #17)" - {
        "simple case" {
            validateModule("""
                class Foo {
                    a: S32 = 0
                    b: S32 = self.a + 5

                    constructor {}
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "are initialized in syntactic order, partial initialization is respected" {
            validateModule("""
                class Foo {
                    a: S32 = self.b + 5
                    b: S32 = 0
                }
            """.trimIndent())
                .shouldFind<UseOfUninitializedClassMemberVariableDiagnostic> {
                    it.member.name.value shouldBe "b"
                }
        }
    }

    "termination" - {
        "termination by either return or throw" {
            validateModule("""
                intrinsic fn fallibleFn() -> S32
                intrinsic fn rewrap(e: Throwable) -> own Throwable
                
                fn test() -> S32 {
                    try {
                        return fallibleFn()
                    } catch e {
                        throw rewrap(e)
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "termination by return try {}" {
            validateModule("""
                intrinsic fn fallibleFn() -> S32
                intrinsic fn rewrap(e: Throwable) -> own Throwable
                
                fn test() -> S32 {
                    return try {
                        fallibleFn()
                    } catch e {
                        throw rewrap(e)
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "else-if chain as a value without an expected type" {
        validateModule("""
            fn test(p: Bool, q: Bool) -> S32 {
                x = if (p) 1 else if (q) 2 else 3
                return x
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }
})