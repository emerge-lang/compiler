package compiler.binding.basetype

import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import compiler.InternalCompilerError
import compiler.ast.*
import compiler.ast.type.*
import compiler.binding.*
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.expression.IrClassFieldAccessExpressionImpl
import compiler.binding.expression.IrVariableAccessExpressionImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrDropStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.type.BoundTypeArgument
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.GenericTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.*
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class BoundClassDestructor(
    override val parentContext: CTContext,
    private val fileContextWithTypeParameters: CTContext,
    override val annotations: BoundAnnotationSet,
    override val declaredTypeParameters: List<BoundTypeParameter>,
    getClassDef: () -> BoundBaseType,
    override val attributes: BoundFunctionAttributeList,
    override val entryDeclaration: BaseTypeDestructorDeclaration,
) : BoundFunction, BoundBaseTypeEntry<BaseTypeDestructorDeclaration> {
    override val annotationTarget = EmergeConstants.CoreModule.Annotations.DESTRUCTOR_TARGET
    val classDef: BoundBaseType by lazy(getClassDef)
    override val declaredAt = entryDeclaration.span
    private val generatedSourceLocation = declaredAt.deriveGenerated()
    override val canonicalName: CanonicalElementName.Function by lazy {
        CanonicalElementName.Function(classDef.canonicalName, "\$destructor")
    }

    override val functionRootContext: ExecutionScopedCTContext = MutableExecutionScopedCTContext.functionRootIn(fileContextWithTypeParameters)

    override val declaresReceiver = true
    override val receiverType: RootResolvedTypeReference by lazy {
        RootResolvedTypeReference(
            functionRootContext,
            AstAbsoluteTypeReference(classDef.canonicalName, span = generatedSourceLocation),
            classDef,
            classDef.typeParameters?.map { boundTypeParam ->
                if (boundTypeParam.isMutabilityParameter) {
                    return@map functionRootContext.resolveTypeArgument(AstMutabilityTypeArgument(null, boundTypeParam.astNode.name, generatedSourceLocation))
                }
                val astParamRef = NamedTypeReference(boundTypeParam.astNode.name.value, span = generatedSourceLocation)
                BoundTypeArgument(
                    functionRootContext,
                    AstSpecificTypeArgument(TypeVariance.UNSPECIFIED, astParamRef),
                    TypeVariance.UNSPECIFIED,
                    GenericTypeReference(
                        astParamRef,
                        boundTypeParam,
                    )
                )
            }
        )
            .withCombinedNullability(TypeReference.Nullability.NOT_NULLABLE)
            .withMutability(TypeMutability.OWN)
            .let { it as RootResolvedTypeReference }
    }
    override val name by lazy { "__${classDef.simpleName}__finalize" }
    override val allTypeParameters = declaredTypeParameters
    override val returnType get() = fileContextWithTypeParameters.swCtx.unit.getBoundReferenceAssertNoTypeParameters(
        declaredAt
    )

    override val parameters by lazy {
        val astParameterList = ParameterList(listOf(
            VariableDeclaration(
                generatedSourceLocation,
                AstAnnotationSet.EMPTY,
                null,
                null,
                Pair(
                    VariableOwnership.BORROWED,
                    KeywordToken(Keyword.BORROW, span = generatedSourceLocation),
                ),
                IdentifierToken(BoundParameterList.RECEIVER_PARAMETER_NAME, generatedSourceLocation),
                // the object may be frozen, and what it holds shared as const; only a token is never frozen
                receiverType.original!!.withMutability(if (classDef.isNonToken) TypeMutability.READONLY else TypeMutability.OWN),
                null,
            )
        ))
        astParameterList.bindTo(functionRootContext)
    }

    val userDefinedCode: BoundCodeChunk by lazy {
        entryDeclaration.code.bindTo(parameters.modifiedContext)
    }

    override val callFrameExitEffectOnInvocation = CallFrameExit.FunctionBehavior(
        throws = CallFrameExit.Occurrence.NEVER,
        terminates = CallFrameExit.Occurrence.POSSIBLY,
    )

    private val seanHelper = SeanHelper()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            annotations.semanticAnalysisPhase1(diagnosis)
            userDefinedCode.semanticAnalysisPhase1(diagnosis)
            parameters.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            annotations.semanticAnalysisPhase2(diagnosis)
            userDefinedCode.semanticAnalysisPhase2(diagnosis)
            userDefinedCode.setNothrow(NothrowViolationDiagnostic.SideEffectBoundary.Function(this))
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            annotations.semanticAnalysisPhase3(diagnosis)
            userDefinedCode.semanticAnalysisPhase3(diagnosis)
        }
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        throw InternalCompilerError("Access checks on destructors are not supposed to happen")
    }

    private val additionalCode = mutableListOf<DestructorCodeGenerator>()

    /**
     * The given action will be executed after the regular destruction process of the class.
     * @param generateAction first parameter: a temporary holding a reference to the object being destructured (self)
     */
    fun addDestructingAction(action: DestructorCodeGenerator) {
        additionalCode.add(action)
    }

    private val backendIr by lazy {
        if (classDef.isCompiledElsewhere) {
            return@lazy IrDestructorImpl(this, null)
        }

        val selfTemporary = IrCreateTemporaryValueImpl(
            IrVariableAccessExpressionImpl(parameters.parameters.single().backendIrDeclaration)
        )
        if (classDef === functionRootContext.swCtx.weak) {
            return@lazy IrDestructorImpl(this, IrCodeChunkImpl(listOf(
                userDefinedCode.toBackendIrStatement(),
                selfTemporary,
                classDef.memberVariables.single().let { holderMemberVar ->
                    val referredObjectTemporary = IrCreateTemporaryValueImpl(
                        IrClassFieldAccessExpressionImpl(
                            IrTemporaryValueReferenceImpl(selfTemporary),
                            holderMemberVar.field.toBackendIr(),
                            holderMemberVar.type!!.toBackendIr(),
                        )
                    )
                    IrCodeChunkImpl(listOf(
                        referredObjectTemporary,
                        IrUnregisterWeakReferenceStatementImpl(
                            classDef.memberVariables.single(),
                            IrTemporaryValueReferenceImpl(selfTemporary),
                            IrTemporaryValueReferenceImpl(referredObjectTemporary),
                        )
                    ))
                },
                dropTypeParameterFieldsIr(selfTemporary),
                IrDeallocateObjectStatementImpl(IrTemporaryValueReferenceImpl(selfTemporary))
            )))
        }

        val additionalCode = additionalCode.map { gen -> gen(selfTemporary) }
        val destructorCode = IrCodeChunkImpl(listOfNotNull(
            userDefinedCode.toBackendIrStatement(),
            selfTemporary,
            IrCodeChunkImpl(classDef.memberVariables.flatMap { memberVar ->
                val memberTemporary = IrCreateTemporaryValueImpl(
                    IrClassFieldAccessExpressionImpl(
                        IrTemporaryValueReferenceImpl(selfTemporary),
                        memberVar.field.toBackendIr(),
                        memberVar.type!!.toBackendIr(),
                    )
                )
                listOf(
                    memberTemporary,
                    IrDropStrongReferenceStatementImpl(memberTemporary),
                )
            }),
            dropTypeParameterFieldsIr(selfTemporary),
        ) + additionalCode + listOf(
            IrDeallocateObjectStatementImpl(IrTemporaryValueReferenceImpl(selfTemporary)),
        ))

        IrDestructorImpl(this, destructorCode)
    }

    private fun dropTypeParameterFieldsIr(selfTemporary: IrCreateTemporaryValue): IrExecutable {
        return IrCodeChunkImpl(classDef.typeParameterFields.values.flatMap { field ->
            val typeTemporary = IrCreateTemporaryValueImpl(
                IrClassFieldAccessExpressionImpl(
                    IrTemporaryValueReferenceImpl(selfTemporary),
                    field.toBackendIr(),
                    field.type.toBackendIr(),
                )
            )
            listOf(
                typeTemporary,
                IrDropStrongReferenceStatementImpl(typeTemporary),
            )
        })
    }

    override fun toBackendIr(): IrFunction {
        return backendIr
    }
}

typealias DestructorCodeGenerator = (self: IrCreateTemporaryValue) -> IrExecutable

private class IrDestructorImpl(
    val dtor: BoundClassDestructor,
    /** null if compiled elsewhere */
    private val code: IrCodeChunk?,
) : IrMemberFunction {
    override val body: IrCodeChunk get() = code ?: throw InternalCompilerError("The code of $canonicalName is in another module")
    override val canonicalName = dtor.canonicalName
    override val parameters = dtor.parameters.parameters.map { it.backendIrDeclaration }
    override val typeParameters = emptyList<IrBaseType.Parameter>()
    override val declaresReceiver = true
    override val returnType = dtor.returnType.toBackendIr()
    override val implementation = IrFunction.Implementation.EMERGE
    override val externalSymbolName: String? = null
    override val isNothrow = dtor.attributes.isDeclaredNothrow
    override val ownerBaseType get() = dtor.classDef.toBackendIr()
    override val overrides = emptySet<IrMemberFunction>()
    override val supportsDynamicDispatch = true
    override val declaredAt = dtor.declaredAt
}

private class IrDeallocateObjectStatementImpl(
    override val value: IrTemporaryValueReference
) : IrDeallocateObjectStatement

private class IrUnregisterWeakReferenceStatementImpl(
    holderMemberVariable: BoundBaseTypeMemberVariable,
    weakObjectTemporary: IrTemporaryValueReference,
    referredObjectTemporary: IrTemporaryValueReference,
) : IrUnregisterWeakReferenceStatement {
    override val referenceStoredIn = object : IrAssignmentStatement.Target.ClassField {
        override val objectValue = weakObjectTemporary
        override val field = holderMemberVariable.field.toBackendIr()
    }

    override val referredObject = referredObjectTemporary
}