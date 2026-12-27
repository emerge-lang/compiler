package compiler.binding.expression

import compiler.ast.expression.AstIndexAccessExpression
import compiler.ast.expression.StringLiteralExpression
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.StringLiteralIndexOutOfBoundsDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import java.math.BigInteger

/**
 * A codepoint of a string literal, e.g. `"#"[0]`. Has the type and value that `String.getAtIndex` would give, but
 * is a constant: it needs no `String` at runtime, and cannot throw.
 */
class BoundStringLiteralCodepointExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstIndexAccessExpression,
    private val stringLiteral: StringLiteralExpression,
    /** the index of the codepoint; not negative */
    private val index: BigInteger,
) : BoundLiteralExpression<AstIndexAccessExpression> {
    override lateinit var type: RootResolvedTypeReference
        private set
    override val modifiedContext get() = context

    /** null if [index] is out of bounds */
    private var codepoint: Int? = null

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        type = context.swCtx.u32.getBoundReferenceAssertNoTypeParameters(declaration.span)

        val codepoints = stringLiteral.content.content.codePoints().toArray()
        codepoint = if (index < codepoints.size.toBigInteger()) codepoints[index.toInt()] else null
        if (codepoint == null) {
            diagnosis.add(StringLiteralIndexOutOfBoundsDiagnostic(declaration.indexExpression, codepoints.size))
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit
    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {}
    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit
    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        // nothing to do; the type is the return type of String.getAtIndex in every context
    }

    override val isEvaluationResultReferenceCounted = false
    override val isEvaluationResultAnchored = true
    override val isCompileTimeConstant = true

    override fun toBackendIrExpression(): IrExpression {
        return IrIntegerLiteralExpressionImpl(codepoint!!.toBigInteger(), type.toBackendIr())
    }
}
