package compiler.binding.expression

import compiler.ast.Expression
import compiler.ast.expression.AstRangeExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.ErroneousType
import compiler.binding.type.NullableTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.diagnostic.FunctionMissingAttributeDiagnostic
import compiler.diagnostic.OperatorNotDeclaredDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic

class BoundRangeExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: AstRangeExpression,
    val hiddenInvocation: BoundInvocationExpression,
) : BoundExpression<Expression> by hiddenInvocation {
    /** the integer type of the needle, if this range is the collection of an `in` check */
    private var expectedElementType: RootResolvedTypeReference? = null

    override fun setExpectedElementType(elementType: BoundTypeReference, diagnosis: Diagnosis) {
        val integerType = (elementType as? NullableTypeReference)?.nested ?: elementType
        if (integerType is RootResolvedTypeReference && integerType.baseType.isCoreIntegerType) {
            expectedElementType = integerType
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        val start = hiddenInvocation.receiverExpression!!
        if (start is BoundNumericLiteral) {
            // a literal as the receiver would default to S32. It takes the type of the end of the range instead;
            // if that isn't known yet (e.g. also a literal), the type of the needle of an enclosing `in` check
            // (`x in -5..=5`). Without that, ranges default to UWord, the type of array indices.
            val end = hiddenInvocation.valueArguments.single()
            val endType = if (end is BoundNumericLiteral) null else end.type?.takeUnless { it is ErroneousType }
            start.setExpectedEvaluationResultType(
                endType
                    ?: expectedElementType
                    ?: context.swCtx.uword.getBoundReferenceAssertNoTypeParameters(declaration.span),
                diagnosis,
            )
        }

        diagnosis.doWithTransformedFindings(hiddenInvocation::semanticAnalysisPhase2) { diags ->
            diags.map { hiddenReporting ->
                if (hiddenReporting !is UnresolvableFunctionOverloadDiagnostic || hiddenReporting.functionNameReference != hiddenInvocation.functionNameToken) {
                    return@map hiddenReporting
                }

                OperatorNotDeclaredDiagnostic(
                    "Range operator ${declaration.operator.name} (function ${hiddenInvocation.functionNameToken.value}) not declared for type ${hiddenReporting.receiverType ?: "<unknown>"}",
                    declaration,
                )
            }
        }

        FunctionMissingAttributeDiagnostic.requireOperatorAttribute(
            hiddenInvocation,
            this,
            diagnosis,
        )
    }
}
