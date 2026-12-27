package compiler.compiler.negative

import compiler.diagnostic.BreakOutsideOfLoopDiagnostic
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.ContinueOutsideOfLoopDiagnostic
import compiler.diagnostic.NullCheckingNonNullableValueDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class LoopErrors : FreeSpec({
    "break outside of loop" {
        validateModule("""
            fn test() {
                break
            }
        """.trimIndent())
            .shouldFind<BreakOutsideOfLoopDiagnostic>()
    }

    "continue outside of loop" {
        validateModule("""
            fn test() {
                continue
            }
        """.trimIndent())
            .shouldFind<ContinueOutsideOfLoopDiagnostic>()
    }

    "foreach" - {
        "not an iterable" {
            validateModule("""
                class NotAnIterable {}
                
                fn test() -> Any {
                    foreach e in NotAnIterable() {
                        return e
                    }
                    
                    return 0
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "own testmodule.NotAnIterable"
                    it.targetType.toString() shouldBe "read emerge.core.range.Iterable<out read Any?>"
                }
                .shouldNotFind<UnresolvableFunctionOverloadDiagnostic>()
        }

        "a string gives its codepoints, without an import" {
            validateModule("""
                fn first(s: String) -> U32? {
                    foreach codepoint in s {
                        return codepoint
                    }

                    return null
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        // the iterable expression must be analysed only once; a second time crashed the compiler for !!
        "not-null assertion on the iterable" {
            validateModule("""
                fn maybe() -> Array<S32>? = null

                fn test() {
                    foreach e in maybe()!! {
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "findings in the iterable expression are reported once" {
            // validateModule de-duplicates the findings, so this collects them itself
            val swCtx = emptySoftwareContext(validate = false)
            swCtx.registerModule(IntegrationTestModule(CanonicalElementName.Package(listOf("testmodule")), emptySet(), lexCode("""
                fn test(numbers: Array<S32>) {
                    foreach e in numbers ?: numbers {
                    }
                }
            """.trimIndent())))
            val diagnosis = CollectingDiagnosis()
            swCtx.doSemanticAnalysis(diagnosis)

            diagnosis.findings.filterIsInstance<NullCheckingNonNullableValueDiagnostic>().size shouldBe 1
        }
    }
})