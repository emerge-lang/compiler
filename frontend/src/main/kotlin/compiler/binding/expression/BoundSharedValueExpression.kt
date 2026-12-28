package compiler.binding.expression

import compiler.InternalCompilerError
import compiler.ast.Expression
import compiler.ast.VariableOwnership
import compiler.ast.expression.AstSharedValueExpression
import compiler.ast.type.TypeReference
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.HeldTemporaries
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.IrCreateStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrDropStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrImplicitEvaluationExpression

/**
 * The one evaluation of an [AstSharedValueExpression]; holds the result in a temporary that the
 * [BoundSharedValueReference]s read.
 */
class BoundSharedValueExpression(
    val value: BoundExpression<*>,
    /**
     * If true, the references may be evaluated after the code using this expression is done with it. The value is then
     * held by the statement that this expression is a part of, which has to
     * * call [applyUsages] at the end of its phase 2
     * * set [statementTemporaries] before generating code
     * * execute [releaseCode] at its end
     */
    private val isHeldByStatement: Boolean = false,
) : BoundExpression<Expression> by value {
    private var irTemporary: IrCreateTemporaryValue? = null

    /** for [isHeldByStatement]: from its evaluation on, the value is one of the temporaries that the statement holds */
    lateinit var statementTemporaries: HeldTemporaries

    private val usages = ArrayList<ValueUsage>()

    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        if (isHeldByStatement) {
            usages.add(valueUsage)
        } else {
            value.setEvaluationResultUsage(valueUsage)
        }
    }

    fun addUsageThroughReference(valueUsage: ValueUsage) {
        if (isHeldByStatement) {
            usages.add(valueUsage)
        }
    }

    /**
     * An expression has only one usage; that is the most demanding one of this expression and all references to it.
     */
    fun applyUsages() {
        check(isHeldByStatement)
        usages
            .maxWithOrNull(compareBy(
                { it.usageOwnership == VariableOwnership.CAPTURED && it.createsReference && !it.isHarmlessReadReference },
                { it.mayMutate },
                { it.usageOwnership == VariableOwnership.CAPTURED },
                { it.createsReference },
            ))
            ?.let(value::setEvaluationResultUsage)
    }

    // if held by the statement, that is what keeps the value alive
    override val isEvaluationResultReferenceCounted get() = !isHeldByStatement && value.isEvaluationResultReferenceCounted
    override val isEvaluationResultAnchored get() = isHeldByStatement || value.isEvaluationResultAnchored

    /** for [isHeldByStatement] */
    val releaseCode: List<IrExecutable> get() {
        check(isHeldByStatement)
        return if (value.isEvaluationResultAnchored) emptyList() else listOf(IrDropStrongReferenceStatementImpl(evaluatedTemporary))
    }

    val evaluatedTemporary: IrCreateTemporaryValue
        get() = irTemporary ?: throw InternalCompilerError("A reference to a shared value is evaluated before the shared value itself")

    /** has to evaluate into [evaluatedTemporary], too, so this cannot be left to [value] */
    override fun toBackendIrStatement(): IrExecutable {
        check(isHeldByStatement)
        return toBackendIrExpression().code
    }

    override fun toBackendIrExpression(): IrImplicitEvaluationExpression {
        val temporary = IrCreateTemporaryValueImpl(value.toBackendIrExpression())
        irTemporary = temporary
        if (isHeldByStatement) {
            statementTemporaries.hold(declaration.span, releaseCode)
        }
        val holdCode = IrCreateStrongReferenceStatementImpl(temporary)
            .takeIf { isHeldByStatement && !value.isEvaluationResultAnchored && !value.isEvaluationResultReferenceCounted }
        return IrImplicitEvaluationExpressionImpl(IrCodeChunkImpl(listOfNotNull(temporary, holdCode)), IrTemporaryValueReferenceImpl(temporary))
    }
}

/**
 * Reads the result of a [BoundSharedValueExpression]. The [BoundSharedValueExpression] does all semantic analysis
 * and keeps the value alive; this is just another read of it.
 */
class BoundSharedValueReference(
    override val context: ExecutionScopedCTContext,
    override val declaration: Expression,
    private val sharedValue: BoundSharedValueExpression,
    /** whether this reference is only evaluated if the value is not null */
    private val isKnownNotNull: Boolean = false,
) : BoundExpression<Expression> {
    override val type: BoundTypeReference? get() = sharedValue.type?.let {
        if (isKnownNotNull) it.withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE) else it
    }
    override val borrowsFrom get() = sharedValue.borrowsFrom
    override val notIsolatedBecause get() = sharedValue.notIsolatedBecause
    override val modifiedContext get() = context

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) = Unit
    override fun setEvaluationResultUsage(valueUsage: ValueUsage) = sharedValue.addUsageThroughReference(valueUsage)
    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) = Unit
    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit
    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit
    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) = Unit

    override val isEvaluationResultReferenceCounted = false
    override val isEvaluationResultAnchored = true
    override val isCompileTimeConstant = false

    override fun toBackendIrExpression(): IrExpression {
        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(emptyList()),
            if (isKnownNotNull) {
                IrTemporaryValueReferenceImpl(sharedValue.evaluatedTemporary, type!!.toBackendIr())
            } else {
                IrTemporaryValueReferenceImpl(sharedValue.evaluatedTemporary)
            },
        )
    }
}
