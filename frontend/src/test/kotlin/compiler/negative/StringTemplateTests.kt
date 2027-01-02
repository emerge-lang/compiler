package compiler.compiler.negative

import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.StringInterpolationNotPrintableDiagnostic
import compiler.diagnostic.UndefinedIdentifierDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.string.shouldContain

class StringTemplateTests : FreeSpec({
    "strings and primitive values" {
        validateModule("""
            fn test(name: String, count: S32, flag: Bool) -> String {
                return "Hello \{name}, \{count} \{flag}"
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "a custom Printable implementation" {
        validateModule("""
            import emerge.std.io.PrintStream

            class Custom : Printable {
                export override fn printTo(self, borrow stream: mut PrintStream) {
                    stream.put("custom")
                }
            }

            fn test() -> String = "\{Custom()}"
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "a generic value bounded by Printable" {
        validateModule("""
            fn test<T : Printable>(value: T) -> String = "\{value}"
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "nested templates and expressions with braces" {
        validateModule("""
            fn test(x: S32, condition: Bool) -> String {
                return "outer \{ "inner \{x}" } \{if condition { "yes"; } else { "no"; }}"
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "a value without an applicable printTo function" {
        validateModule("""
            class NotPrintable {}
            fn test() -> String = "\{NotPrintable()}"
        """.trimIndent())
            .shouldFind<StringInterpolationNotPrintableDiagnostic> {
                it.receiverType.toString() shouldContain "NotPrintable"
            }
    }

    "a nullable value" {
        validateModule("""
            fn test(value: String?) -> String = "\{value}"
        """.trimIndent())
            .shouldFind<StringInterpolationNotPrintableDiagnostic>()
    }

    "errors inside the expression are preserved" {
        validateModule("""
            fn test() -> String = "\{missing}"
        """.trimIndent())
            .shouldFind<UndefinedIdentifierDiagnostic>()
            .shouldNotFind<StringInterpolationNotPrintableDiagnostic>()
    }

    "templates are potentially throwing" {
        validateModule("""
            nothrow fn test(value: S32) -> String = "\{value}"
        """.trimIndent())
            .shouldFind<NothrowViolationDiagnostic>(allowMultiple = true)
    }

    "the result is a String" {
        validateModule("""
            fn test(value: S32) -> S32 = "\{value}"
        """.trimIndent())
            .shouldFind<ReturnTypeMismatchDiagnostic>()
    }

    "generated factory names are independent of shadowing" {
        validateModule("""
            typealias String = S32
            typealias InMemoryPrintStream = S32
            fn test(value: S32) = "\{value}"
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }
})
