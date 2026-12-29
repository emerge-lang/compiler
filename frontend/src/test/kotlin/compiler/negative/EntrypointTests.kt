package compiler.compiler.negative

import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.IllegalMainSignatureDiagnostic
import compiler.diagnostic.MissingMainFunctionDiagnostic
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldNotBeEmpty
import io.kotest.matchers.types.shouldBeInstanceOf
import io.kotest.matchers.string.shouldContain

/**
 * Any module can have a `main` function. The one of the module that starts the program has to be there, and every
 * function of that name has to be suitable to start one.
 */
class EntrypointTests : FreeSpec({
    fun module(name: String, code: String) = IntegrationTestModule.of(name, "package $name\n" + code.trimIndent())

    /**
     * Analyses the given modules as one program.
     * @param entrypoint the module that starts the program; null if the modules are compiled separately, then that is
     * decided later
     */
    fun analyze(vararg modules: IntegrationTestModule, entrypoint: String? = null): Collection<Diagnostic> {
        val swCtx = emptySoftwareContext(
            validate = false,
            entrypointModule = entrypoint?.let { CanonicalElementName.Package(listOf(it)) },
        )
        modules.forEach(swCtx::registerModule)
        val diagnosis = CollectingDiagnosis()
        modules.forEach { it.lexerDiagnostics.forEach(diagnosis::add) }
        swCtx.doSemanticAnalysis(diagnosis)
        return diagnosis.findings.toSet()
    }

    fun Collection<Diagnostic>.errors() = filter { it.severity >= Diagnostic.Severity.ERROR }

    "a program that is compiled as a whole is started by its entrypoint module" - {
        "which has a main function" {
            analyze(module("app", "fn main() {}"), entrypoint = "app").errors().shouldBeEmpty()
            analyze(module("app", "import emerge.platform.World\nfn main(world: mut World) {}"), entrypoint = "app").errors().shouldBeEmpty()
        }

        "so a main function anywhere else doesn't help" {
            for (app in listOf("fn foo() {}", "value: S32 = 1", "class C {\n fn main(self) {}\n}")) {
                analyze(module("app", app), module("lib", "fn main() {}"), entrypoint = "app")
                    .errors().single().shouldBeInstanceOf<MissingMainFunctionDiagnostic>()
            }
        }

        "the function named main has to be able to start a program" - {
            for (main in listOf("fn main() -> S32 = 3", "fn main() -> S32 {\n return 3\n}")) {
                val finding = analyze(module("app", main), entrypoint = "app").errors().single()
                    .shouldBeInstanceOf<IllegalMainSignatureDiagnostic>()
                finding.message shouldContain "returns nothing"
            }
        }
    }

    "modules that are compiled separately don't have to have a main function" {
        analyze(module("app", "fn main() {}"), module("lib", "fn main() {}")).errors().shouldBeEmpty()
        analyze(module("lib", "fn foo() {}")).errors().shouldBeEmpty()

        // what is there has to be able to start a program, as any module can be the one that does
        analyze(module("lib", "fn main() -> S32 = 3")).errors().shouldNotBeEmpty()
    }
})
