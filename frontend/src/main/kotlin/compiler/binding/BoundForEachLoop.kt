package compiler.binding

import compiler.binding.context.effect.SingletonEphemeralStateClass.Companion.getEphemeralState
import compiler.binding.context.effect.CallFrameExit
import compiler.util.mapToBackendIrWithDebugLocations
import compiler.ast.AstForEachLoop
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.LoopExecutionScopedCTContext
import compiler.binding.context.LoopExitJoinExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.IrLoopImpl
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrLoop

class BoundForEachLoop(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstForEachLoop,
    /** the receiver of the `asRange()` invocation that initializes [rangeHolderDeclaration] */
    val iterableExpression: BoundExpression<*>,
    val rangeHolderDeclaration: BoundVariable,
    /** the span of the code that [AstForEachLoop] generates around the user's code */
    private val generatedSpan: Span,
    val cursorInBodyDeclaration: BoundVariable,
    val advanceRange: BoundExecutable<*>,
    private val loopContext: LoopExecutionScopedCTContext<*>,
    val body: BoundCodeChunk,
) : BoundLoop<AstForEachLoop> {
    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        rangeHolderDeclaration.setNothrow(boundary)
        cursorInBodyDeclaration.setNothrow(boundary)
        advanceRange.setNothrow(boundary)
        body.setNothrow(boundary)
    }

    private val seanHelper = SeanHelper()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            rangeHolderDeclaration.semanticAnalysisPhase1(diagnosis)
            cursorInBodyDeclaration.semanticAnalysisPhase1(diagnosis)
            advanceRange.semanticAnalysisPhase1(diagnosis)
            body.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            // phase 2 of iterableExpression happens here, as the receiver of the asRange() invocation; it must not
            // happen a second time, as most expressions don't tolerate that
            diagnosis.doWithTransformedFindings(rangeHolderDeclaration::semanticAnalysisPhase2) { findings ->
                val notAnIterableError = iterableExpression.type?.evaluateAssignabilityTo(context.swCtx.iterable.getBoundReferenceWithNoneOrWildcardTypeArguments(
                    declaration.foreachKeyword.span
                ), iterableExpression.declaration.span)
                if (notAnIterableError == null) {
                    findings
                } else {
                    // the findings about the generated code, e.g. that there is no asRange(), would only confuse;
                    // the ones from within iterableExpression stay
                    findings.filter { it.span != generatedSpan } + notAnIterableError
                }
            }
            cursorInBodyDeclaration.semanticAnalysisPhase2(diagnosis)
            advanceRange.semanticAnalysisPhase2(diagnosis)
            body.semanticAnalysisPhase2(diagnosis)
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            rangeHolderDeclaration.semanticAnalysisPhase3(diagnosis)
            cursorInBodyDeclaration.semanticAnalysisPhase3(diagnosis)
            advanceRange.semanticAnalysisPhase3(diagnosis)
            body.semanticAnalysisPhase3(diagnosis)
        }
    }

    override fun visitReadsBeyond(
        boundary: CTContext,
        visitor: ImpurityVisitor,
    ) {
        rangeHolderDeclaration.visitReadsBeyond(boundary, visitor)
        body.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(
        boundary: CTContext,
        visitor: ImpurityVisitor,
    ) {
        rangeHolderDeclaration.visitWritesBeyond(boundary, visitor)
        body.visitWritesBeyond(boundary, visitor)
    }

    private val _modifiedContext = MutableExecutionScopedCTContext.deriveFrom(LoopExitJoinExecutionScopedCTContext(
        context,
        body.modifiedContext,
        loopContext,
    ))
    override val modifiedContext: ExecutionScopedCTContext = _modifiedContext

    override fun setExpectedReturnType(
        type: BoundTypeReference,
        diagnosis: Diagnosis,
    ) {
        rangeHolderDeclaration.setExpectedReturnType(type, diagnosis)
        cursorInBodyDeclaration.setExpectedReturnType(type, diagnosis)
        advanceRange.setExpectedReturnType(type, diagnosis)
        body.setExpectedReturnType(type, diagnosis)
    }

    override lateinit var irLoopNode: IrLoop
        private set
    override lateinit var irBeforeContinue: IrExecutable
        private set

    private val backendIr: IrCodeChunk by lazy {
        val cursorInBodyIr = cursorInBodyDeclaration.toBackendIrStatement()
        irBeforeContinue = advanceRange.toBackendIrStatement()
        val actualBodyIr = body.toBackendIrStatement()
        // the cursor and the variables in the body; the scope of these is an iteration, but it's not that of the [body]
        val releaseLocals = if (body.modifiedContext.getEphemeralState(CallFrameExit).isGuaranteedToReturnThrowOrTerminate) {
            emptyList()
        } else {
            body.modifiedContext.getScopeLocalDeferredCode().mapToBackendIrWithDebugLocations()
        }
        irLoopNode = IrLoopImpl(IrCodeChunkImpl(
            listOf(cursorInBodyIr, actualBodyIr) + releaseLocals + irBeforeContinue
        ))

        // [modifiedContext] doesn't cover the variable, so the enclosing scope won't release it
        val releaseRange = rangeHolderDeclaration.modifiedContext.getContextLocalDeferredCode().mapToBackendIrWithDebugLocations()

        IrCodeChunkImpl(listOf(
            rangeHolderDeclaration.toBackendIrStatement(),
            irLoopNode,
        ) + releaseRange)
    }

    override fun toBackendIrStatement(): IrExecutable {
        return backendIr
    }
}