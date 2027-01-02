package compiler.binding

import compiler.InternalCompilerError
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import compiler.ast.Executable
import compiler.ast.FunctionDeclaration
import compiler.ast.VariableOwnership
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeVariance
import compiler.binding.context.CTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.context.effect.SingletonEphemeralStateClass.Companion.getEphemeralState
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.canNeverTakeIsolatedValue
import compiler.binding.expression.IrReturnStatementImpl
import compiler.binding.expression.IrVariableAccessExpressionImpl
import compiler.binding.expression.ReturnValueFromFunctionUsage
import compiler.binding.misc_ir.IrCreateStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.misc_ir.IrUpdateSourceLocationStatementImpl
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.binding.type.TypeUseSite
import compiler.diagnostic.*
import compiler.handleCyclicInvocation
import compiler.lexer.Span
import compiler.util.mapToBackendIrWithDebugLocations
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable

/**
 * Describes the presence/avaiability of a (class member) function in a context.
 * Refers to the original declaration and holds a reference to the appropriate context
 * so that [BaseType]s for receiver, parameters and return type can be resolved.
 */
abstract class BoundDeclaredFunction(
    final override val parentContext: CTContext,
    final override val annotations: BoundAnnotationSet,
    final override val functionRootContext: MutableExecutionScopedCTContext,
    val declaration: FunctionDeclaration,
    final override val attributes: BoundFunctionAttributeList,
    final override val declaredTypeParameters: List<BoundTypeParameter>,
    final override val parameters: BoundParameterList,
    val body: Body?,
) : BoundFunction {
    final override val declaredAt = declaration.declaredAt
    final override val name: String = declaration.name.value

    final override val allTypeParameters get()= functionRootContext.allTypeParameters.toList()

    final override val receiverType: BoundTypeReference?
        get() = parameters.declaredReceiver?.typeAtDeclarationTime

    final override val declaresReceiver = parameters.declaredReceiver != null

    final override var returnType: BoundTypeReference? = null
        private set

    private val seanHelper = SeanHelper()

    /** applies the `Suppress` annotations on this function to everything in it, null if there are no annotations */
    private val suppression = if (annotations.annotations.isEmpty()) null else DiagnosticSuppression()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            annotations.semanticAnalysisPhase1(diagnosis)
            semanticAnalysisPhase1WithoutAnnotations(suppression?.wrap(diagnosis) ?: diagnosis)
        }
    }

    private fun semanticAnalysisPhase1WithoutAnnotations(diagnosis: Diagnosis) {
        attributes.semanticAnalysisPhase1(diagnosis)

        declaredTypeParameters.forEach { it.semanticAnalysisPhase1(diagnosis) }
        parameters.semanticAnalysisPhase1(diagnosis)

        if (declaration.parsedReturnType != null) {
            returnType = functionRootContext.resolveType(declaration.parsedReturnType)
            if (body !is Body.SingleExpression) {
                returnType = returnType?.defaultMutabilityTo(TypeMutability.READONLY)
            }
        }

        this.body?.semanticAnalysisPhase1(diagnosis)

        returnType?.let {
            body?.setExpectedReturnType(it, diagnosis)
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            annotations.semanticAnalysisPhase2(diagnosis)
            suppression?.setSuppressedTypesAndDrain(annotations.suppressedDiagnosticTypes)
            semanticAnalysisPhase2WithoutAnnotations(suppression?.wrap(diagnosis) ?: diagnosis)
        }
    }

    private fun semanticAnalysisPhase2WithoutAnnotations(diagnosis: Diagnosis) {
        handleCyclicInvocation(
            context = this,
            action = { this.body?.semanticAnalysisPhase2(diagnosis) },
            onCycle = {
                diagnosis.typeDeductionError(
                    "Cannot infer the return type of function $name because the type inference is cyclic here. Specify the type of one element explicitly.",
                    declaredAt
                )
            }
        )

        if (returnType == null) {
            if (this.body is Body.SingleExpression) {
                this.returnType = this.body.expression.type
            } else {
                this.returnType = functionRootContext.swCtx.unit.getBoundReferenceAssertNoTypeParameters(declaredAt)
                    .withMutability(TypeMutability.READONLY)
            }
        }

        receiverType?.let {
            it.validate(TypeUseSite.InUsage(it.span, this), diagnosis)
        }
        parameterTypes.forEach {
            it?.validate(TypeUseSite.InUsage(it.span, this), diagnosis)
        }
        returnType?.let {
            val returnTypeUseSite = TypeUseSite.OutUsage(
                declaration.parsedReturnType?.span
                    ?: this.declaredAt,
                this,
            )
            it.validate(returnTypeUseSite, diagnosis)
        }
        declaredTypeParameters.forEach {
            it.semanticAnalysisPhase2(diagnosis)
            if (it.astNode.variance != TypeVariance.UNSPECIFIED) {
                diagnosis.varianceOnFunctionTypeParameter(it)
            }
        }
        body?.semanticAnalysisPhase2(diagnosis)
        if (attributes.isDeclaredNothrow) {
            body?.setNothrow(NothrowViolationDiagnostic.SideEffectBoundary.Function(this))
        }

        attributes.firstAccessorAttribute?.kind?.validateContract(this, diagnosis)
    }

    /**
     * A function without a body that returns `own` gives an `own` value only if everything it is passed is isolated
     * (see [compiler.binding.expression.isIsolatedValue]); a parameter that can never take an isolated value makes
     * that impossible for every call.
     */
    private fun validateOwnResultCanBeIsolated(diagnosis: Diagnosis) {
        if (!attributes.impliesNoBody) {
            return
        }
        val returnType = returnType ?: return
        if (returnType.mutability != TypeMutability.OWN || returnType.isTokenByBaseType() || returnType.holdsOnlyConst()) {
            return
        }
        parameters.parameters
            .filter { it.canNeverTakeIsolatedValue() }
            .forEach { diagnosis.add(OwnResultNeverIsolatedDiagnostic(this, it)) }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            annotations.semanticAnalysisPhase3(diagnosis)
            semanticAnalysisPhase3WithoutAnnotations(suppression?.wrap(diagnosis) ?: diagnosis)
        }
    }

    private fun semanticAnalysisPhase3WithoutAnnotations(diagnosis: Diagnosis) {
        if (declaration.parsedReturnType == null && body is Body.SingleExpression) {
            warnIfInferredTypeIsExported(attributes.visibility, (this as? BoundMemberFunction)?.ownerBaseType, this, returnType, declaredAt, diagnosis)
        }
        validateOwnResultCanBeIsolated(diagnosis)

        declaredTypeParameters.forEach { it.semanticAnalysisPhase3(diagnosis) }

        if (body != null) {
            body.semanticAnalysisPhase3(diagnosis)

            // assure all paths return or throw
            if (!body.modifiedContext.getEphemeralState(CallFrameExit).isGuaranteedToReturnThrowOrTerminate) {
                val localReturnType = returnType
                // if the function is declared to return Unit a return of Unit is implied and should be inserted by backends
                // if this is a single-expression function (fun a() = 3), return is implied
                if (localReturnType == null || this.body !is Body.SingleExpression) {
                    val isImplicitUnitReturn = localReturnType is RootResolvedTypeReference && localReturnType.baseType == functionRootContext.swCtx.unit
                    if (!isImplicitUnitReturn) {
                        diagnosis.uncertainTermination(this)
                    }
                }
            }
        }
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        return attributes.visibility.validateAccessFrom(location, this, diagnosis)
    }

    // refcounting for parameters
    init {
        if (body != null) {
            parameters.parameters.asSequence()
                .filter { it.ownershipAtDeclarationTime == VariableOwnership.CAPTURED }
                .forEach { param ->
                    functionRootContext.addDeferredCode(DeferredLocalVariableGCRelease(param))
                }
        }
    }

    val backendImplementation: IrFunction.Implementation get() = when {
        body != null -> IrFunction.Implementation.EMERGE
        attributes.externalAttribute?.ffiName?.value == "C" -> IrFunction.Implementation.EXTERNAL_C
        attributes.impliesNoBody -> IrFunction.Implementation.INTRINSIC
        else -> IrFunction.Implementation.ABSTRACT
    }

    fun getFullBodyBackendIr(): IrCodeChunk? {
        if (body == null) {
            return null
        }

        val refcountIncrements = ArrayList<IrExecutable>(parameters.parameters.size + 1)
        refcountIncrements.add(IrUpdateSourceLocationStatementImpl(declaredAt))
        parameters.parameters.asSequence()
            .filter { it.ownershipAtDeclarationTime == VariableOwnership.CAPTURED }
            .forEach { param ->
                val tmp = IrCreateTemporaryValueImpl(IrVariableAccessExpressionImpl(param.backendIrDeclaration))
                refcountIncrements.add(tmp)
                refcountIncrements.add(IrCreateStrongReferenceStatementImpl(tmp))
            }

        // return statements and single-expression bodies release the parameters themselves; this is for the implied
        // `return Unit` at the end of the body
        val refcountDecrementsAtEnd = if (body is Body.Full && !body.modifiedContext.getEphemeralState(CallFrameExit).isGuaranteedToReturnThrowOrTerminate) {
            functionRootContext.getScopeLocalDeferredCode().mapToBackendIrWithDebugLocations()
        } else {
            emptyList()
        }

        return IrCodeChunkImpl(refcountIncrements + body.toBackendIr().components + refcountDecrementsAtEnd)
    }

    sealed interface Body : BoundExecutable<Executable> {
        fun toBackendIr(): IrCodeChunk

        class SingleExpression(
            private val bodyDeclaration: FunctionDeclaration.Body.SingleExpression,
            val expression: BoundExpression<*>,
        ) : Body, BoundExecutable<Executable> by expression {
            private var expectedReturnType: BoundTypeReference? = null
            private val seanHelper = SeanHelper()

            override fun setExpectedReturnType(type: BoundTypeReference, diagnosis: Diagnosis) {
                expectedReturnType = type
                expression.setExpectedEvaluationResultType(type, diagnosis)
            }

            override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
                seanHelper.phase1(diagnosis) {
                    expression.semanticAnalysisPhase1(diagnosis)
                    expression.markEvaluationResultUsed()
                }
            }

            override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
                seanHelper.phase2(diagnosis) {
                    expression.semanticAnalysisPhase2(diagnosis)
                    expression.setEvaluationResultUsage(ReturnValueFromFunctionUsage(
                        expectedReturnType,
                        bodyDeclaration.equalsOperatorToken.span,
                    ))
                }
            }

            override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
                seanHelper.phase3(diagnosis) {
                    expression.semanticAnalysisPhase3(diagnosis)
                    // a declared type that is erroneous has been reported already, so a mismatch is only a consequence of that
                    expectedReturnType?.takeUnless { it.isPartiallyUnresolved }?.let { declaredReturnType ->
                        expression.type?.let { actualReturnType ->
                            actualReturnType.evaluateAssignabilityTo(declaredReturnType, expression.declaration.span)
                                ?.wrapIfMismatch(::ReturnTypeMismatchDiagnostic)
                                ?.let(diagnosis::add)
                        }
                    }
                }
            }

            // same as BoundReturnExpression: the caller receives a strong reference to the result
            override fun toBackendIr(): IrCodeChunk {
                if (expression.type!!.isNonNullableNothing) {
                    return IrCodeChunkImpl(listOf(
                        IrUpdateSourceLocationStatementImpl(expression.declaration.span),
                        expression.toBackendIrStatement(),
                    ))
                }

                val resultTemporary = IrCreateTemporaryValueImpl(expression.toBackendIrExpression())
                val resultRefIncrement = IrCreateStrongReferenceStatementImpl(resultTemporary).takeUnless { expression.isEvaluationResultReferenceCounted }
                return IrCodeChunkImpl(
                    listOfNotNull(
                        IrUpdateSourceLocationStatementImpl(expression.declaration.span),
                        resultTemporary,
                        resultRefIncrement,
                    ) +
                    context.getFunctionDeferredCode().mapToBackendIrWithDebugLocations() +
                    listOf(IrReturnStatementImpl(IrTemporaryValueReferenceImpl(resultTemporary)))
                )
            }
        }

        /** see [FunctionDeclaration.Body.CompiledElsewhere] */
        class CompiledElsewhere(empty: BoundCodeChunk) : Body, BoundExecutable<Executable> by empty {
            override fun toBackendIr(): IrCodeChunk {
                throw InternalCompilerError("The code of functions in other modules is not available")
            }
        }

        class Full(val code: BoundCodeChunk) : Body, BoundExecutable<Executable> by code {
            override fun toBackendIr(): IrCodeChunk {
                return code.toBackendIrStatement()
            }
        }
    }
}