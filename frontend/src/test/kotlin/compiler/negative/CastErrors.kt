package compiler.compiler.negative

import compiler.diagnostic.TypeArgumentMutabilityNotCheckableDiagnostic
import compiler.diagnostic.ForbiddenCastDiagnostic
import io.kotest.core.spec.style.FreeSpec

/**
 * An object doesn't know the mutability of the references to it, so a cast cannot make a reference more than it is.
 */
class CastErrors : FreeSpec({
    val declarations = """
        interface Foo {}
        class Bar : Foo {}
    """.trimIndent()

    "mutability of the value" - {
        "can be kept" {
            validateModule("""
                $declarations
                fn test(x: mut Any) -> mut Foo = x as mut Foo
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "can be weakened" {
            validateModule("""
                $declarations
                fn test(x: mut Any) -> read Foo = x as read Foo
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "cannot be strengthened" {
            validateModule("""
                $declarations
                fn test(x: read Any) -> mut Foo = x as mut Foo
            """.trimIndent())
                .shouldFind<ForbiddenCastDiagnostic>()

            validateModule("""
                $declarations
                fn test(x: read Any) -> const Foo = x as const Foo
            """.trimIndent())
                .shouldFind<ForbiddenCastDiagnostic>()
        }

        "own is never the target" {
            validateModule("""
                $declarations
                fn test(x: mut Any) -> mut Foo = x as own Foo
            """.trimIndent())
                .shouldFind<ForbiddenCastDiagnostic>()
        }

        "a safe cast follows the same rules" {
            validateModule("""
                $declarations
                fn test(x: read Any) -> mut Foo? = x as? mut Foo
            """.trimIndent())
                .shouldFind<ForbiddenCastDiagnostic>()
        }

        "types that are const by themselves need no proof" {
            validateModule("""
                fn test(x: read Any) -> const String = x as String
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "type arguments can be read ones" {
        validateModule("""
            $declarations
            fn b(x: read Any) -> Array<Foo> = x as Array<Foo>
            fn c(x: read Any) -> Array<in Bar> = x as Array<in Bar>
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "owned type arguments can be of any mutability, the runtime knows it and what they hold freezes along with them" {
        validateModule("""
            $declarations
            fn a(x: read Any) -> Array<mut Foo> = x as Array<mut Foo>
            fn d(x: Array<out Foo>) -> Array<const Bar> = x as Array<const Bar>
            fn r(x: read Any) -> Array<ref const Foo> = x as Array<ref const Foo>
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "ref type arguments cannot be mut, objects don't know whether they own what they hold" - {
        "mut" {
            validateModule("""
                $declarations
                fn a(x: read Any) -> Array<ref mut Foo> = x as Array<ref mut Foo>
            """.trimIndent())
                .shouldFind<TypeArgumentMutabilityNotCheckableDiagnostic>()
        }

        "deeper down" {
            validateModule("""
                $declarations
                fn e(x: read Any) -> Array<Array<ref mut Foo>> = x as Array<Array<ref mut Foo>>
            """.trimIndent())
                .shouldFind<TypeArgumentMutabilityNotCheckableDiagnostic>()
        }

        "in a type check" {
            validateModule("""
                $declarations
                fn f(x: read Any) -> Bool = x is Array<ref mut Foo>
            """.trimIndent())
                .shouldFind<TypeArgumentMutabilityNotCheckableDiagnostic>()
        }
    }

    "a type parameter as the target" - {
        "is left to the check at runtime, where the mutability of the type argument is known" {
            validateModule("""
                fn castTo<T>(x: read Any) -> T = x as T
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "cannot be of a stronger mutability than the value, where its bound says so already" {
            validateModule("""
                $declarations
                fn castTo<T : mut Foo>(x: read Any) -> T = x as T
            """.trimIndent())
                .shouldFind<ForbiddenCastDiagnostic>()
        }
    }
})
