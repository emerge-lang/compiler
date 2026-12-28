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

    "equality" - {
        val declarations = """
            atom Red
            atom Green
            atom Blue
            typealias Color = Red | Green | Blue
        """.trimIndent()

        "atoms are equatable, also in nothrow code" {
            validateModule("""
                $declarations
                nothrow fn test1() -> Bool = Red == Red
                nothrow fn test2() -> Bool = Red == Green
                nothrow fn test3() -> Bool = Red != Blue
                nothrow fn test4(c: Color) -> Bool = c == Green
                nothrow fn test5(c: Color, d: Color) -> Bool = c == d
                nothrow fn test6(c: Color?) -> Bool = c?.equals(Red) ?: false
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an atom is equatable with anything" {
            validateModule("""
                $declarations
                fn test1() -> Bool = Red == 5
                fn test2(x: Any?) -> Bool = Red == x
                fn test3() -> Equatable<Any?> = Red
            """.trimIndent()) should haveNoDiagnostics()
        }

        "Unit is equatable" {
            validateModule("""
                nothrow fn test() -> Bool = Unit == Unit
            """.trimIndent()) should haveNoDiagnostics()
        }

        "atoms that implement an interface keep its members on a union" {
            validateModule("""
                interface Named {
                    fn name(self) -> String
                }
                atom Red : Named {
                    override fn name(self) -> String = "red"
                }
                atom Green : Named {
                    override fn name(self) -> String = "green"
                }
                fn test(c: Red | Green) -> String = if (c == Red) c.name() else "not red"
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an atom cannot declare equals" {
            validateModule("""
                atom A {
                    override nothrow operator fn equals(self, borrow other: read Any?) -> Bool = false
                }
            """.trimIndent())
                .shouldFind<IllegalAtomDeclarationDiagnostic> {
                    it.message shouldContain "compared by identity"
                }
        }

        "an atom cannot declare equals with another signature, either" {
            validateModule("""
                atom A {
                    fn equals(self, other: S32) -> Bool = false
                }
            """.trimIndent())
                .shouldFind<IllegalAtomDeclarationDiagnostic> {
                    it.message shouldContain "compared by identity"
                }
        }

        "declaring Atom as a supertype is a duplicate" {
            validateModule("""
                import emerge.core.atoms.Atom
                atom A : Atom
            """.trimIndent())
                .shouldFind<DuplicateSupertypeDiagnostic>()
        }

        "Atom is not imported by default" {
            validateModule("""
                fn test(x: Atom) {}
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic>()
        }

        "Atom can be imported" {
            validateModule("""
                import emerge.core.atoms.Atom
                atom A
                nothrow fn test(x: Atom, y: Atom) -> Bool = x == y
                fn test2() -> Atom = A
            """.trimIndent()) should haveNoDiagnostics()
        }

        "atoms are hashable" {
            validateModule("""
                import emerge.core.hash.*
                $declarations
                fn test1() -> Hashable = Red
                fn test2(c: Color) -> Hashable = c
                fn test3(c: Color) -> UWord = c.hashWith(PolynomialRollingHash.default())
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an atom can declare its own hashInto" {
            validateModule("""
                import emerge.core.hash.HashState
                atom Pinned {
                    override fn hashInto(self, borrow state: mut HashState<*>) {
                        state.addRaw(7)
                    }
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an atom whose supertype is equatable with something else" {
            validateModule("""
                interface Named : Equatable<Named> {}
                atom A : Named
            """.trimIndent())
                .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic>()
        }
    }
})
