package compiler.compiler.negative

import compiler.diagnostic.ElementNotAccessibleDiagnostic
import compiler.diagnostic.HiddenTypeExposedDiagnostic
import compiler.diagnostic.IllegalTypeAliasDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.UnknownTypeDiagnostic
import compiler.diagnostic.UnreachableWhenElseBranchDiagnostic
import compiler.diagnostic.WhenNotExhaustiveDiagnostic
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.beInstanceOf

class TypeAliasErrors : FreeSpec({
    "an alias stands for its type" {
        validateModule("""
            class X {}
            class Y {}
            typealias XOrY = X | Y
            typealias Number = S32
            fn test(p: XOrY) -> X | Y = p
            fn test2(n: Number) -> S32 = n + 1
            fn test3(p: XOrY?) -> XOrY? = p
        """.trimIndent()) should haveNoDiagnostics()
    }

    "an alias to an atom evaluates to the instance" {
        validateModule("""
            atom A
            typealias Same = A
            fn test() -> A = Same
        """.trimIndent()) should haveNoDiagnostics()
    }

    "a value of a different type is not assignable" {
        validateModule("""
            class X {}
            class Y {}
            typealias JustX = X
            fn test(y: Y) -> JustX = y
        """.trimIndent())
            .shouldFind<ReturnTypeMismatchDiagnostic>()
    }

    "an alias to an unknown type" {
        validateModule("""
            typealias Foo = Bar
            fn test() {}
        """.trimIndent())
            .shouldFind<UnknownTypeDiagnostic>()
    }

    "an alias that refers to itself" {
        validateModule("""
            class X {}
            typealias A = B | X
            typealias B = A
            fn test(a: A) {}
        """.trimIndent())
            .shouldFind<IllegalTypeAliasDiagnostic>(allowMultiple = true) {
                it.message shouldContain "refers to itself"
            }
    }

    "an alias takes no type arguments" {
        validateModule("""
            typealias Number = S32
            fn test(n: Number<S32>) {}
        """.trimIndent())
            .shouldFind<IllegalTypeAliasDiagnostic> {
                it.message shouldContain "no type arguments"
            }
    }

    "an alias with the name of a class" {
        validateModule("""
            class X {}
            typealias X = S32
            fn test() {}
        """.trimIndent())
            .shouldFind<IllegalTypeAliasDiagnostic> {
                it.message shouldContain "more than once"
            }
    }

    "two aliases with the same name" {
        validateModule("""
            typealias X = S32
            typealias X = String
            fn test() {}
        """.trimIndent())
            .shouldFind<IllegalTypeAliasDiagnostic> {
                it.message shouldContain "more than once"
            }
    }

    "across modules" - {
        "an exported alias can be imported" {
            validateModules(
                IntegrationTestModule.of("module_A", """
                    package module_A

                    export class X {}
                    export class Y {}
                    export typealias XOrY = X | Y
                """.trimIndent()),
                IntegrationTestModule.of("module_B", """
                    package module_B

                    import module_A.XOrY

                    fn test(p: XOrY) -> XOrY = p
                """.trimIndent(), uses = setOf(CanonicalElementName.Package(listOf("module_A")))),
            ) should haveNoDiagnostics()
        }

        "an alias that isn't exported cannot be used" {
            validateModules(
                IntegrationTestModule.of("module_A", """
                    package module_A

                    export class X {}
                    typealias JustX = X
                """.trimIndent()),
                IntegrationTestModule.of("module_B", """
                    package module_B

                    import module_A.*

                    fn test(p: JustX) {}
                """.trimIndent(), uses = setOf(CanonicalElementName.Package(listOf("module_A")))),
            )
                .shouldFind<ElementNotAccessibleDiagnostic> {
                    it.element should beInstanceOf<compiler.binding.BoundTypeAlias>()
                }
        }

        "an exported alias cannot expose a type that isn't" {
            validateModule("""
                class X {}
                export typealias JustX = X
            """.trimIndent())
                .shouldFind<HiddenTypeExposedDiagnostic>()
        }
    }

    "enums: atoms in a union" - {
        val declarations = """
            atom Red
            atom Green
            atom Blue
            typealias Color = Red | Green | Blue
        """.trimIndent()

        "a when over all atoms needs no else" {
            validateModule("""
                $declarations
                fn name(c: Color) -> String = when c {
                    is Red -> "red"
                    is Green -> "green"
                    is Blue -> "blue"
                }
                fn test() -> String = name(Green)
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a missing atom is reported" {
            validateModule("""
                $declarations
                fn name(c: Color) -> String = when c {
                    is Red -> "red"
                    is Green -> "green"
                }
            """.trimIndent())
                .shouldFind<WhenNotExhaustiveDiagnostic> {
                    it.missingClasses.map { c -> c.simpleName } shouldBe listOf("Blue")
                    it.missesNull shouldBe false
                }
        }

        "an else after all atoms is unreachable" {
            validateModule("""
                $declarations
                fn name(c: Color) -> String = when c {
                    is Red -> "red"
                    is Green -> "green"
                    is Blue -> "blue"
                    else -> "?"
                }
            """.trimIndent())
                .shouldFind<UnreachableWhenElseBranchDiagnostic>()
        }

        "a nullable enum needs a null branch" {
            validateModule("""
                $declarations
                fn name(c: Color?) -> String = when c {
                    null -> "none"
                    is Red -> "red"
                    is Green -> "green"
                    is Blue -> "blue"
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "smart cast to an atom" {
            validateModule("""
                $declarations
                fn test(c: Color) -> Red? {
                    if c is Red {
                        return c
                    }
                    return null
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
