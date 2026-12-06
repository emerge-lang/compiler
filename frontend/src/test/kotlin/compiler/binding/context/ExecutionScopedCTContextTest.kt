package compiler.compiler.binding.context

import compiler.binding.context.DeferrableExecutable
import compiler.binding.context.ModuleContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.PackageContext
import compiler.binding.context.SoftwareContext
import compiler.binding.context.SourceFileRootContext
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.inspectors.forNone
import io.kotest.matchers.shouldBe

class ExecutionScopedCTContextTest : FreeSpec({
    "single lineage" - {
        val functionBoundary = MutableExecutionScopedCTContext.functionRootIn(mockSourceFileContext())
        val functionDeferredOne = DeferrableStub()
        functionBoundary.addDeferredCode(functionDeferredOne)
        val functionDeferredTwo = DeferrableStub()
        functionBoundary.addDeferredCode(functionDeferredTwo)

        val scopeBoundary = MutableExecutionScopedCTContext.deriveNewScopeFrom(functionBoundary)
        val scopeBoundaryDeferredOne = DeferrableStub()
        scopeBoundary.addDeferredCode(scopeBoundaryDeferredOne)
        val scopeBoundaryDeferredTwo = DeferrableStub()
        scopeBoundary.addDeferredCode(scopeBoundaryDeferredTwo)

        val leafContext = MutableExecutionScopedCTContext.deriveFrom(scopeBoundary)
        val leafDeferredOne = DeferrableStub()
        leafContext.addDeferredCode(leafDeferredOne)
        val leafDeferredTwo = DeferrableStub()
        leafContext.addDeferredCode(leafDeferredTwo)

        "defer in single context" {
            val deferreds = leafContext.getContextLocalDeferredCode().toList()
            deferreds shouldBe listOf(
                leafDeferredTwo,
                leafDeferredOne
            )
        }

        "defer up to scope boundary" {
            val deferreds = leafContext.getScopeLocalDeferredCode().toList()
            deferreds shouldBe listOf(
                leafDeferredTwo,
                leafDeferredOne,
                scopeBoundaryDeferredTwo,
                scopeBoundaryDeferredOne,
            )
        }

        "defer up to function boundary" {
            val deferreds = leafContext.getFunctionDeferredCode().toList()
            deferreds shouldBe listOf(
                leafDeferredTwo,
                leafDeferredOne,
                scopeBoundaryDeferredTwo,
                scopeBoundaryDeferredOne,
                functionDeferredTwo,
                functionDeferredOne,
            )
        }
    }
    "split lineage" - {
        val functionBoundary = MutableExecutionScopedCTContext.functionRootIn(mockSourceFileContext())
        val functionDeferred = DeferrableStub()
        functionBoundary.addDeferredCode(functionDeferred)

        val stepOne = MutableExecutionScopedCTContext.deriveFrom(functionBoundary)
        val branchOne = MutableExecutionScopedCTContext.deriveNewScopeFrom(stepOne)
        val branchOneDeferred = DeferrableStub()
        branchOne.addDeferredCode(branchOneDeferred)
        val branchTwo = MutableExecutionScopedCTContext.deriveNewScopeFrom(stepOne)
        val branchTwoDeferred = DeferrableStub()
        branchTwo.addDeferredCode(branchTwoDeferred)

        val continueStep = MutableExecutionScopedCTContext.deriveFrom(stepOne)
        val commonDeferrableLast = DeferrableStub()
        continueStep.addDeferredCode(commonDeferrableLast)

        "branch one" - {
            "scope local" {
                val deferreds = branchOne.getScopeLocalDeferredCode().toList()
                deferreds shouldBe listOf(
                    branchOneDeferred
                )
            }

            "all function" {
                val deferreds = branchOne.getFunctionDeferredCode().toList()
                deferreds shouldBe listOf(
                    branchOneDeferred,
                    functionDeferred
                )
            }
        }

        "branch two" - {
            "scope local" {
                val deferreds = branchTwo.getScopeLocalDeferredCode().toList()
                deferreds shouldBe listOf(
                    branchTwoDeferred
                )
            }

            "all function" {
                val deferreds = branchTwo.getFunctionDeferredCode().toList()
                deferreds shouldBe listOf(
                    branchTwoDeferred,
                    functionDeferred
                )
            }
        }

        "continuation scope" - {
            "scope local should exclude branches" {
                val deferreds = continueStep.getScopeLocalDeferredCode()
                deferreds.forNone {
                    it shouldBe branchOneDeferred
                }
                deferreds.forNone {
                    it shouldBe branchTwoDeferred
                }
            }

            "all function should exclude branches" {
                val deferreds = continueStep.getScopeLocalDeferredCode()
                deferreds.forNone {
                    it shouldBe branchOneDeferred
                }
                deferreds.forNone {
                    it shouldBe branchTwoDeferred
                }
            }
        }
    }
})

private fun mockSourceFileContext(): SourceFileRootContext {
    val name = CanonicalElementName.Package(listOf("mock"))
    return SourceFileRootContext(PackageContext(ModuleContext(name, emptySet(), SoftwareContext()), name), name)
}

/** Only compared by identity */
private class DeferrableStub : DeferrableExecutable {
    override val span = Span.UNKNOWN
    override fun toBackendIrStatement(): IrExecutable = throw UnsupportedOperationException()
}
