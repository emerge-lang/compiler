package compiler.compiler

import compiler.compiler.negative.IntegrationTestModule
import compiler.compiler.negative.emptySoftwareContext
import compiler.compiler.negative.registerModule
import compiler.compiler.negative.shouldHaveNoDiagnostics
import compiler.diagnostic.CollectingDiagnosis
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.comparables.shouldBeLessThan
import kotlin.time.Duration.Companion.seconds
import kotlin.time.measureTime

/**
 * The time to analyze a function must not grow with the third power of the number of branches in it. The limit is far
 * above the time it should take (2s), and far below the time it takes when that isn't the case (80s).
 */
class AnalysisTimeTests : FreeSpec({
    "many branches in one function" {
        val branches = (1..200).joinToString(separator = "\n") {
            "if p {\nset x = $it\n} else {\nf(x)\n}\nif p {\nf(x)\n}"
        }
        val swCtx = emptySoftwareContext(validate = false)
        swCtx.registerModule(IntegrationTestModule.of("testmodule", """
            package testmodule
            fn f(p: S32) {}
            fn test(p: Bool) {
                var x: S32 = 0
                $branches
            }
        """.trimIndent()))
        val diagnosis = CollectingDiagnosis()

        measureTime { swCtx.doSemanticAnalysis(diagnosis) } shouldBeLessThan 30.seconds
        Pair(swCtx, diagnosis.findings.toSet()).shouldHaveNoDiagnostics()
    }
})
