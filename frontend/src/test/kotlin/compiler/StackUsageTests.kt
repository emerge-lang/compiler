package compiler.compiler

import compiler.binding.context.SoftwareContext
import compiler.compiler.negative.IntegrationTestModule
import compiler.compiler.negative.emptySoftwareContext
import compiler.compiler.negative.registerModule
import compiler.compiler.negative.shouldHaveNoDiagnostics
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnostic
import io.kotest.core.spec.style.FreeSpec

/**
 * The stack the compiler needs must not grow with the number of statements in a function: each statement is bound to
 * a context derived from that of the statement before it.
 */
class StackUsageTests : FreeSpec({
    val nStatements = 2000

    fun manyStatements(statement: (Int) -> String): String = (1..nStatements).joinToString(separator = "\n", transform = statement)

    // only some of the statements branch: the time it takes to analyze a function grows with the third power of the
    // number of branches in it
    fun isBranch(statementIndex: Int) = statementIndex % 500 == 0

    "many statements in one function" - {
        "invocations" {
            compileWithSmallStack("""
                fn f(p: Bool) {}
                fn test() {
                    ${manyStatements { "f(true)" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }

        "invocations without arguments" {
            compileWithSmallStack("""
                fn f() {}
                fn test() {
                    ${manyStatements { "f()" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }

        "nested invocations and casts" {
            compileWithSmallStack("""
                fn f(p: Bool) {}
                fn test() {
                    ${manyStatements { "f((5 as S32).pow(2) == 25)" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }

        "variables" {
            compileWithSmallStack("""
                fn f(p: S32) {}
                fn test() {
                    ${manyStatements { "v$it: S32 = $it\nf(v$it)" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }

        "branches" {
            compileWithSmallStack("""
                fn f(p: S32) {}
                fn test(p: Bool) {
                    var x: S32 = 0
                    ${manyStatements { if (!isBranch(it)) "f(x)" else "if p {\nset x = $it\n} else {\nf(x)\n}\nif p {\nf(x)\n}" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }

        "loops" {
            compileWithSmallStack("""
                fn f(p: S32) {}
                fn test(p: Bool, q: Bool) {
                    ${manyStatements { if (!isBranch(it)) "f($it)" else "while p {\nf($it)\nif q {\nbreak\n}\n}" }}
                }
            """.trimIndent()).shouldHaveNoDiagnostics()
        }
    }
})

/**
 * Does the semantic analysis and the generation of IR with a stack of 1MiB, the default of the JVM on most platforms;
 * the tests run with a much larger one because the parser needs it.
 */
private fun compileWithSmallStack(code: String): Pair<SoftwareContext, Collection<Diagnostic>> {
    val module = IntegrationTestModule.of("testmodule", "package testmodule\n$code")
    val swCtx = emptySoftwareContext(validate = false)
    swCtx.registerModule(module)
    val diagnosis = CollectingDiagnosis()

    var error: Throwable? = null
    val thread = Thread(null, {
        swCtx.doSemanticAnalysis(diagnosis)
        if (diagnosis.findings.none { it.severity >= Diagnostic.Severity.ERROR }) {
            swCtx.toBackendIr()
        }
    }, "small-stack", 1024L * 1024L)
    thread.setUncaughtExceptionHandler { _, ex -> error = ex }
    thread.start()
    thread.join()
    error?.let { throw AssertionError("compiler crashed: $it\n" + it.stackTrace.take(25).joinToString("\n"), it) }

    return Pair(swCtx, diagnosis.findings.toSet())
}
