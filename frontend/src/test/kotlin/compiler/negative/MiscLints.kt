package compiler.compiler.negative

import compiler.diagnostic.NullCheckingNonNullableValueDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.UnsafeObjectTraversalDiagnostic
import io.kotest.core.spec.style.FreeSpec

class MiscLints : FreeSpec({
    "null-coalesce on non-nullable value is reported" {
        validateModule("""
            fn test(p: String) -> String {
                return p ?: "default"
            }
        """.trimIndent())
            .shouldFind<NullCheckingNonNullableValueDiagnostic>()
    }

    "null-coalesce on a member of a nullable receiver" - {
        val declarations = """
            class X {
                y: S32 = 0
                get fn z(self) -> S32 = 0
            }
        """.trimIndent()

        "field with plain access" {
            validateModule("""
                $declarations
                fn test(x: X?) -> S32 = x.y ?: 1
            """.trimIndent())
                .shouldFind<UnsafeObjectTraversalDiagnostic>()
                .shouldNotFind<NullCheckingNonNullableValueDiagnostic>()
                .shouldNotFind<ReturnTypeMismatchDiagnostic>()
        }

        "getter with plain access" {
            validateModule("""
                $declarations
                fn test(x: X?) -> S32 = x.z ?: 1
            """.trimIndent())
                .shouldFind<UnsafeObjectTraversalDiagnostic>()
                .shouldNotFind<NullCheckingNonNullableValueDiagnostic>()
                .shouldNotFind<ReturnTypeMismatchDiagnostic>()
        }

        "safe field and getter accesses" {
            validateModule("""
                $declarations
                fn field(x: X?) -> S32 = x?.y ?: 1
                fn getter(x: X?) -> S32 = x?.z ?: 1
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "non-null asserted field and getter accesses" {
            validateModule("""
                $declarations
                fn field(x: X?) -> S32 = x!!.y
                fn getter(x: X?) -> S32 = x!!.z
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }
})
