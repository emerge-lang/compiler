package compiler.binding.expression

import compiler.InternalCompilerError
import compiler.ast.Expression
import compiler.ast.expression.StringTemplateExpression
import compiler.ast.type.TypeMutability
import compiler.binding.BoundCodeChunk
import compiler.binding.SeanHelper
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.InvocationJoinExecutionScopedCTContext
import compiler.binding.context.MultiBranchJoinExecutionScopedCTContext
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.ErroneousType
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.StringInterpolationNotPrintableDiagnostic
import io.github.tmarsteel.emerge.common.EmergeConstants

class BoundStringTemplateExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: StringTemplateExpression,
    val desugared: BoundCodeChunk,
    val interpolationInvocations: List<BoundInvocationExpression>,
) : BoundExpression<Expression> by desugared {
    /** Leaves the generated scope while retaining effects on variables from the enclosing scope. */
    override val modifiedContext: ExecutionScopedCTContext = MultiBranchJoinExecutionScopedCTContext(
        context,
        listOf(InvocationJoinExecutionScopedCTContext(context, desugared.modifiedContext)),
    )

    override val type: BoundTypeReference? by lazy {
        context.swCtx.string
            .getBoundReferenceAssertNoTypeParameters(declaration.span)
            .withMutability(TypeMutability.OWN)
    }

    override val isCompileTimeConstant = false

    private val printableType: BoundTypeReference by lazy {
        val baseType = context.swCtx.resolveBaseType(EmergeConstants.StdModule.PRINTABLE_TYPE_NAME)
            ?: throw InternalCompilerError("Could not find emerge.std.Printable")
        baseType.getBoundReferenceAssertNoTypeParameters(declaration.span)
    }

    private val seanHelper = SeanHelper()
    private var generatedCodeAnalyzed = false

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = seanHelper.phase1(diagnosis) {
        desugared.semanticAnalysisPhase1(diagnosis)
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = seanHelper.phase2(diagnosis) {
        var canAnalyzeGeneratedCode = true

        for (index in interpolationInvocations.indices) {
            val receiver = interpolationInvocations[index].receiverExpression!!
            receiver.semanticAnalysisPhase2(diagnosis)

            if (classify(receiver.type) == InterpolationValidity.INVALID) {
                canAnalyzeGeneratedCode = false
                val interpolation = declaration.interpolations[index]
                diagnosis.add(StringInterpolationNotPrintableDiagnostic(
                    receiver.type,
                    interpolation.openingDelimiter.span .. interpolation.closingDelimiter.span,
                ))
            }
        }

        if (canAnalyzeGeneratedCode) {
            desugared.semanticAnalysisPhase2(diagnosis)
            generatedCodeAnalyzed = true
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = seanHelper.phase3(diagnosis, false) {
        if (generatedCodeAnalyzed) {
            desugared.semanticAnalysisPhase3(it)
        }
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        if (generatedCodeAnalyzed) {
            desugared.visitReadsBeyond(boundary, visitor)
        }
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        if (generatedCodeAnalyzed) {
            desugared.visitWritesBeyond(boundary, visitor)
        }
    }

    private fun classify(type: BoundTypeReference?): InterpolationValidity {
        if (type == null || type is ErroneousType) {
            return InterpolationValidity.UNKNOWN
        }
        if (type.isNullable) {
            return InterpolationValidity.INVALID
        }
        if (type.baseTypeOfLowerBound == context.swCtx.string) {
            return InterpolationValidity.VALID
        }

        return if (type.evaluateAssignabilityTo(printableType, declaration.span) == null) {
            InterpolationValidity.VALID
        } else {
            InterpolationValidity.INVALID
        }
    }

    private enum class InterpolationValidity {
        VALID,
        INVALID,
        UNKNOWN,
    }
}
