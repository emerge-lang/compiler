package compiler.compiler.negative

import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.StringLiteralIndexOutOfBoundsDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrIntegerLiteralExpression
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

class StringLiteralIndexTests : FreeSpec({
    "is a constant of type U32" - {
        for ((expression, codepoint) in listOf(
            "\"#\"[0]" to 0x23,
            "\"abc\"[2]" to 0x63,
            "\"abc\"[0x1]" to 0x62,
            "\"\\n\"[0]" to 0x0A,
            // counts codepoints, neither UTF-16 units nor bytes
            "\"😀b\"[0]" to 0x1F600,
            "\"😀b\"[1]" to 0x62,
        )) {
            expression {
                val ir = validateModule("x = $expression")
                    .shouldHaveNoDiagnostics()
                    .moduleBackendIrAssumingNoErrors()
                val value = ir.packages.flatMap { it.variables }.single().initializer
                value.shouldBeInstanceOf<IrIntegerLiteralExpression>().value shouldBe codepoint.toBigInteger()
                value.evaluatesTo.toString() shouldBe "const emerge.core.U32"
            }
        }
    }

    "can be used in nothrow functions" {
        validateModule("""
            nothrow fn isHash(codepoint: U32) -> Bool = codepoint == "#"[0]
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "an index that isn't constant can throw" {
        validateModule("""
            nothrow fn codepointAt(index: UWord) -> U32 = "#"[index]
        """.trimIndent())
            .shouldFind<NothrowViolationDiagnostic>()
    }

    "doesn't adapt to other types" {
        validateModule("""
            fn test() -> S32 = "#"[0]
        """.trimIndent())
            .shouldFind<ReturnTypeMismatchDiagnostic>()
    }

    "index out of bounds" {
        validateModule("""
            x = "ä😀"[2]
        """.trimIndent())
            .shouldFind<StringLiteralIndexOutOfBoundsDiagnostic> {
                it.nCodepoints shouldBe 2
            }

        validateModule("""
            x = ""[0]
        """.trimIndent())
            .shouldFind<StringLiteralIndexOutOfBoundsDiagnostic>()
    }
})
