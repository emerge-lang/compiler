package compiler.compiler.negative

import compiler.ast.type.TypeMutability
import compiler.binding.context.ExecutionScopedCTContext
import compiler.diagnostic.AbstractInheritedFunctionNotImplementedDiagnostic
import compiler.diagnostic.ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic
import compiler.diagnostic.IllegalMixinRepetitionDiagnostic
import compiler.diagnostic.MixinNotAllowedDiagnostic
import compiler.diagnostic.ObjectUsedBeforeMixinInitializationDiagnostic
import compiler.diagnostic.UnusedMixinDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.VariableUsedAfterLifetimeDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.inspectors.forExactly
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

class MixinErrors : FreeSpec({
    "mixin in top level fn" {
        validateModule("""
            class Foo {}
            fn test() {
                mixin Foo
            }
        """.trimIndent())
            .shouldFind<MixinNotAllowedDiagnostic>()
    }

    "mixin in member function" {
        validateModule("""
            class Foo {}
            class Bar {
                fn test() {
                    mixin Foo
                }
            }
        """.trimIndent())
            .shouldFind<MixinNotAllowedDiagnostic>()
    }

    "mixin must be an own value" {
        validateModule("""
            interface I {
                fn test(self) -> S32
            }
            class Foo : I {
                override fn test(self) = 3
            }
            class Bar : I {
                constructor {
                    mixin Foo as read Foo
                }
            }
        """.trimIndent())
            .shouldFind<ValueNotAssignableDiagnostic> {
                it.targetType.mutability shouldBe TypeMutability.OWN
                it.sourceType.mutability shouldBe TypeMutability.READONLY
            }
    }

    "mixin must not be null" {
        validateModule("""
            interface I {
                fn test(self) -> S32
            }
            intrinsic fn provideSomeI() -> own I?
            class Bar : I {
                constructor {
                    mixin provideSomeI()
                }
            }
        """.trimIndent())
            .shouldFind<ValueNotAssignableDiagnostic> {
                it.sourceType.isNullable shouldBe true
                it.targetType.isNullable shouldBe false
            }
    }

    "mixin is captured" {
        validateModule("""
            interface I {
                fn test(self) -> S32
            }
            intrinsic fn provideSomeI() -> own I
            intrinsic fn useSomeI(borrow value: read I)
            class Bar : I {
                constructor {
                    mixinValue: own _ = provideSomeI()
                    mixin mixinValue
                    useSomeI(mixinValue)
                }
            }
        """.trimIndent())
            .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                it.variable.name.value shouldBe "mixinValue"
            }
    }

    "use of self before all mixins are initialized" {
        validateModule("""
            interface I {
                fn test(self) -> S32
            }
            intrinsic fn provideSomeI() -> own I
            class Bar : I {
                constructor { 
                    self.bla()
                    mixin provideSomeI()
                }
                
                fn bla(self) {}
            }
        """.trimIndent())
            .shouldFind<ObjectUsedBeforeMixinInitializationDiagnostic>()
    }

    "member initialization with a mixin after branches that may throw" - {
        "a throwing branch plus an initializing other branch is accepted" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Bool
                intrinsic fn makeEx() -> own Throwable
                class Bar : I {
                    x: S32

                    constructor {
                        mixin provideSomeI()
                        if flipCoin() {
                            throw makeEx()
                        } else {
                            set self.x = 3
                        }
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "initialization on every throwing path is accepted" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Bool
                intrinsic fn makeEx() -> own Throwable
                class Bar : I {
                    x: S32

                    constructor {
                        mixin provideSomeI()
                        if flipCoin() {
                            set self.x = 1
                            throw makeEx()
                        } else {
                            set self.x = 2
                            throw makeEx()
                        }
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "a path that may complete normally without initialization remains diagnosed" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Bool
                intrinsic fn makeEx() -> own Throwable
                class Bar : I {
                    x: S32

                    constructor {
                        mixin provideSomeI()
                        if flipCoin() {
                            if flipCoin() {
                                throw makeEx()
                            }
                        } else {
                            set self.x = 3
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic> {
                    it.memberDeclaration.name.value shouldBe "x"
                }
        }
    }

    "indirect inheritance" - {
        "mixin can handle indirectly inherited fn" {
            validateModule(
                """
                interface A {
                    fn test(self) -> S32
                }
                interface B : A { }
                intrinsic fn provideSomeB() -> own B
                class C : B {
                    constructor {
                        mixin provideSomeB()
                    }
                }
            """.trimIndent()
            )
                .shouldHaveNoDiagnostics()
        }
    }

    "unused mixin" - {
        "no applicable type" {
            validateModule("""
                interface A {
                    fn test(self) -> S32
                }
                class M {
                    intrinsic fn bla(self) -> Bool
                }
                
                class Test : A {
                    constructor {
                        mixin M()
                    }
                }
            """.trimIndent())
                .ignore<AbstractInheritedFunctionNotImplementedDiagnostic>()
                .shouldFind<UnusedMixinDiagnostic>()
        }

        "override present" {
            validateModule("""
                interface A {
                    fn test(self) -> S32
                }
                class M : A {
                    fn test(self) -> S32 = 3
                }
                
                class Test : A {
                    constructor {
                        mixin M()
                    }
                    
                    override fn test(self) -> S32 = 1
                }
            """.trimIndent())
                .shouldFind<UnusedMixinDiagnostic>()
        }
    }

    "illegal mixin repetition" - {
        "only in then-branch of if" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Bool
                class Bar : I {
                    constructor {
                        if flipCoin() {
                            mixin provideSomeI()
                        } else {
                            
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }

        "only in else-branch of if" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Bool
                class Bar : I {
                    constructor {
                        if flipCoin() {
                            
                        } else {
                            mixin provideSomeI()
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }

        "in two branches of if" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Boolean
                class Bar : I {
                    constructor {
                        mixedIn = provideSomeI()
                        if flipCoin() {
                            mixin mixedIn                            
                        } else {
                            mixin mixedIn
                        }
                    }
                }
            """.trimIndent())
                .second
                .forExactly(2) {
                    it.shouldBeInstanceOf<IllegalMixinRepetitionDiagnostic>()
                    it.repetition shouldBe ExecutionScopedCTContext.Repetition.MAYBE
                }
        }

        "in while" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn flipCoin() -> Boolean
                class Bar : I {
                    constructor {
                        while (flipCoin()) {
                            mixin provideSomeI()
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }

        "in foreach" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                intrinsic fn getSomeArray() -> Array<S32>
                class Bar : I {
                    constructor {
                        foreach i in getSomeArray() {
                            mixin provideSomeI()
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }

        "in try" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                class Bar : I {
                    constructor {
                        try {
                            mixin provideSomeI()
                        }
                        catch e {}
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }

        "in catch" {
            validateModule("""
                interface I {
                    fn test(self) -> S32
                }
                intrinsic fn provideSomeI() -> own I
                fn doSomethingRisky() -> Bool = true
                class Bar : I {
                    constructor {
                        try {
                            doSomethingRisky()
                        }
                        catch e {
                            mixin provideSomeI()
                        }
                    }
                }
            """.trimIndent())
                .shouldFind<IllegalMixinRepetitionDiagnostic>()
        }
    }
})