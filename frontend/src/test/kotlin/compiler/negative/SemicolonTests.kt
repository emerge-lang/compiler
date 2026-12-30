package compiler.compiler.negative

import compiler.parser.SourceFileRule
import compiler.parser.grammar.rule.MatchingResult
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.types.shouldBeInstanceOf

/**
 * A semicolon is an alternative to the semantic newline (roadmap item 0.32): it terminates statements and
 * declarations. Unlike the newline, the semicolon is never skipped between tokens, so it is valid exactly
 * where a newline would be required, and an error everywhere else.
 */
class SemicolonTests : FreeSpec({
    "semicolons terminate statements and declarations" - {
        "in a code chunk on a single line" {
            validateModule("""
                fn test() -> S32 { var a: S32 = 1; set a = 2; return a; }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "mixed with newlines, including at the end of lines" {
            validateModule("""
                fn test() -> S32 {
                    var a: S32 = 1;
                    var b: S32 = 2;
                    return a + b
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "in a class body on a single line" {
            validateModule("""
                class Box { var x: S32 = 0; var y: S32 = 2; }
                fn test() -> S32 {
                    var box = Box()
                    return box.x + box.y
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "after a function with an expression body" {
            validateModule("""
                fn one() -> S32 = 1;
                fn test() -> S32 = one();
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "after a constructor declaration" {
            validateModule("""
                class Box { x: S32; nothrow constructor { set self.x = 3; }; fn sum(self) -> S32 = self.x; }
                fn test() -> S32 {
                    var box = Box()
                    return box.sum()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "in when branches" {
            validateModule("""
                fn test(x: S32) -> S32 = when x {
                    1 -> 10; 2 -> 20; else -> 30
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "after top-level declarations" {
            validateModule("""
                atom Red
                atom Green
                typealias Color = Red | Green;
                LIMIT: S32 = 3;
                fn test() -> S32 = LIMIT;
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "after the package declaration and an import" {
            val tokens = lexCode("package testmodule; import emerge.core.annotations.FunctionTarget;", false)
            val result = SourceFileRule.match(tokens, tokens.first().span.sourceFile)
            result.shouldBeInstanceOf<MatchingResult.Success<*>>()
        }
    }

    "semicolons are not skipped between tokens" - {
        "in an argument list" {
            assertDoesNotParse("fn test() -> S32 = f(1;)")
        }

        "between arguments" {
            assertDoesNotParse("fn test() -> S32 = f(1; 2)")
        }

        "between the arguments of a nested call" {
            assertDoesNotParse("fn test() -> S32 = f(a(), b();, c())")
        }

        "in an array literal" {
            assertDoesNotParse("fn test() -> Array<S32> = [1; 2]")
        }

        "as an empty statement" {
            assertDoesNotParse("fn test() { ; }")
        }
    }
})

private fun assertDoesNotParse(code: String) {
    val tokens = lexCode(code, false)
    val result = SourceFileRule.match(tokens, tokens.first().span.sourceFile)
    result.shouldBeInstanceOf<MatchingResult.Error>()
}
