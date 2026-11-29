package compiler.compiler.negative

import compiler.ast.BaseTypeConstructorDeclaration
import compiler.ast.BaseTypeDestructorDeclaration
import compiler.ast.BaseTypeMemberVariableDeclaration
import compiler.diagnostic.*
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.beInstanceOf

/**
 * An `atom` is a stateless class with exactly one, static instance; its name evaluates to that instance.
 */
class AtomErrors : FreeSpec({
    "declaration" - {
        "without a body" {
            validateModule("""
                atom A
                atom B
                fn test() {}
            """.trimIndent()) should haveNoDiagnostics()
        }

        "with member functions, implementing an interface" {
            validateModule("""
                interface Named {
                    fn name(self) -> String
                }
                atom A : Named {
                    override fn name(self) -> String = "A"
                    fn twice(self, x: S32) -> S32 = x * 2
                }
                fn test() -> String = A.name()
                fn test2() -> S32 = A.twice(3)
                fn test3() -> Named = A
            """.trimIndent()) should haveNoDiagnostics()
        }

        "member variables are not allowed" {
            validateModule("""
                atom A {
                    x: S32 = 3
                }
            """.trimIndent())
                .shouldFind<EntryNotAllowedInBaseTypeDiagnostic> {
                    it.violatingEntry should beInstanceOf<BaseTypeMemberVariableDeclaration>()
                    it.message shouldContain "atoms"
                }
        }

        "constructors are not allowed" {
            validateModule("""
                atom A {
                    constructor {}
                }
            """.trimIndent())
                .shouldFind<EntryNotAllowedInBaseTypeDiagnostic> {
                    it.violatingEntry should beInstanceOf<BaseTypeConstructorDeclaration>()
                }
        }

        "destructors are not allowed" {
            validateModule("""
                atom A {
                    destructor {}
                }
            """.trimIndent())
                .shouldFind<EntryNotAllowedInBaseTypeDiagnostic> {
                    it.violatingEntry should beInstanceOf<BaseTypeDestructorDeclaration>()
                }
        }

        "type parameters are not allowed" {
            validateModule("""
                atom A<T>
            """.trimIndent())
                .shouldFind<IllegalAtomDeclarationDiagnostic>()
        }

        "an atom cannot be a token" - {
            "declared token" {
                validateModule("""
                    token atom A
                """.trimIndent())
                    .shouldFind<IllegalAtomDeclarationDiagnostic>()
            }

            "declared unique" {
                validateModule("""
                    unique atom A
                """.trimIndent())
                    .shouldFind<IllegalAtomDeclarationDiagnostic>()
            }

            "through a token supertype" {
                validateModule("""
                    token interface Port {}
                    atom A : Port
                """.trimIndent())
                    .shouldFind<IllegalAtomDeclarationDiagnostic>()
            }
        }
    }

    "the instance" - {
        "the name of an atom evaluates to its instance" {
            validateModule("""
                atom A
                fn test() -> A = A
                fn test2() -> Any = A
                fn test3() -> const A {
                    x = A
                    return x
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "Unit is an atom" {
            validateModule("""
                fn test() -> Unit = Unit
                fn test2() -> Any = Unit
            """.trimIndent()) should haveNoDiagnostics()
        }

        "the constructor cannot be invoked" {
            validateModule("""
                atom A
                fn test() = A()
            """.trimIndent())
                .shouldFind<UnresolvableFunctionOverloadDiagnostic>()
        }

        "is distinguishes atoms" {
            validateModule("""
                atom A
                atom B
                fn test(x: Any) -> Bool = x is A
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
