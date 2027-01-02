package compiler.binding.basetype

import compiler.InternalCompilerError
import compiler.binding.type.TypeUseSite
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import compiler.binding.context.effect.SingletonEphemeralStateClass.Companion.getEphemeralState
import compiler.util.mapToBackendIrWithDebugLocations
import compiler.binding.context.effect.CallFrameExit
import compiler.ast.type.SlotOwnership
import compiler.ast.BaseTypeConstructorDeclaration
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.binding.*
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.effect.PartialObjectInitialization
import compiler.binding.context.effect.VariableInitialization
import compiler.binding.expression.IrReturnStatementImpl
import compiler.binding.expression.IrVariableAccessExpressionImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrReifiedTypeExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.misc_ir.IrUpdateSourceLocationStatementImpl
import compiler.binding.type.*
import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import compiler.diagnostic.*
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.lexer.IdentifierToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.*
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import java.util.*

/**
 * The constructor of a class that, once compiled, does the basic bootstrapping:
 * 1. accept values for the constructor-initialized member variables
 * 2. allocate memory for the new object
 * 3. initialize all member variables as appropriate / as defined in their initializer expressions
 * 4. execute user-defined code additionally defined in a `constructor { ... }` block in the class definition
 */
class BoundClassConstructor(
    fileContextWithDeclaredTypeParameters: CTContext,
    private val constructorFunctionRootContext: ConstructorRootContext,
    override val declaredTypeParameters: List<BoundTypeParameter>,
    private val typeParameterForDecoratorMutability: BoundTypeParameter?,
    private val additionalTypeParameters: List<BoundTypeParameter>,
    override val annotations: BoundAnnotationSet,
    override val parameters: BoundParameterList,
    private val selfVariableForInitCode: BoundVariable,
    private val mutableContextBeforeInitCode: MutableExecutionScopedCTContext,
    val boundInitCode: BoundCodeChunk,
    private val mutableContextBeforeBody: MutableExecutionScopedCTContext,
    val boundBody: BoundCodeChunk,
    override val entryDeclaration: BaseTypeConstructorDeclaration,
    val buildReceiverType: (Span) -> AstAbsoluteTypeReference,
    getClassDef: () -> BoundBaseType,
) : BoundFunction, BoundBaseTypeEntry<BaseTypeConstructorDeclaration> {
    override val annotationTarget = EmergeConstants.CoreModule.Annotations.CONSTRUCTOR_TARGET
    override val parentContext = fileContextWithDeclaredTypeParameters

    val classDef: BoundBaseType by lazy(getClassDef)

    /** whether [parameter] initializes a member variable that refers to its object, see [compiler.ast.type.SlotOwnership] */
    fun initializesReferringMember(parameter: BoundParameter): Boolean = classDef.memberVariables.any {
        it.isConstructorParameterInitialized && it.name == parameter.name && it.ownership == SlotOwnership.REF
    }
    private val generatedSourceLocation = entryDeclaration.span.deriveGenerated()
    override val canonicalName: CanonicalElementName.Function by lazy {
        CanonicalElementName.Function(classDef.canonicalName, "\$constructor")
    }
    override val functionRootContext = constructorFunctionRootContext

    override val declaredAt get() = entryDeclaration.span
    override val receiverType = null
    override val declaresReceiver = false
    override val name get() = classDef.simpleName
    override val attributes = BoundFunctionAttributeList(constructorFunctionRootContext, { this }, entryDeclaration.attributes)
    override val allTypeParameters: List<BoundTypeParameter> = declaredTypeParameters + listOfNotNull(typeParameterForDecoratorMutability) + additionalTypeParameters

    val mixins: Set<BoundMixinStatement> = constructorFunctionRootContext.mixins

    private val ownSelfBaseTypeRef by lazy {
        parentContext.resolveType(
            buildReceiverType(declaredAt)
                .withMutability(TypeMutability.OWN)
        )
    }
    override val returnType by lazy {
        if (typeParameterForDecoratorMutability == null) {
            return@lazy ownSelfBaseTypeRef
        }

        // the object has the mutability of the values it decorates
        ownSelfBaseTypeRef.withMutabilityParameter(GenericTypeReference(
            NamedTypeReference(IdentifierToken(typeParameterForDecoratorMutability.name, generatedSourceLocation)),
            typeParameterForDecoratorMutability,
        ))
    }

    private val seanHelper = SeanHelper()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            // this has to be done first to make sure the type parameters are registered in the ctor function context
            allTypeParameters.forEach { it.semanticAnalysisPhase1(diagnosis) }

            attributes.semanticAnalysisPhase1(diagnosis)
            annotations.semanticAnalysisPhase1(diagnosis)
            selfVariableForInitCode.semanticAnalysisPhase1(diagnosis)
            parameters.semanticAnalysisPhase1(diagnosis)
            boundInitCode.semanticAnalysisPhase1(diagnosis)
            boundBody.semanticAnalysisPhase1(diagnosis)

            // this is necessary because the context structure hides the member variable initializations from
            // ctor parameters. This hiding is also necessary.
            mutableContextBeforeInitCode.trackSideEffect(VariableInitialization.WriteToVariableEffect(selfVariableForInitCode))
            mutableContextBeforeInitCode.trackSideEffect(PartialObjectInitialization.Effect.MarkObjectAsEntirelyUninitializedEffect(selfVariableForInitCode, classDef))

            /**
             * normally, we could rely on the assignments in boundInitCode to do their part in tracking their
             * initialization. However, the scope of the code that has access to the ctor params is intentionally limited,
             * so the information doesn't carry over. It has to be done again.
             */
            mutableContextBeforeBody.trackSideEffect(VariableInitialization.WriteToVariableEffect(selfVariableForInitCode))
            mutableContextBeforeBody.trackSideEffect(PartialObjectInitialization.Effect.MarkObjectAsEntirelyUninitializedEffect(selfVariableForInitCode, classDef))
            classDef.memberVariables
                .asSequence()
                .filter { it.isConstructorParameterInitialized }
                .forEach {
                    mutableContextBeforeBody.trackSideEffect(PartialObjectInitialization.Effect.WriteToMemberVariableEffect(selfVariableForInitCode, it))
                }
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            allTypeParameters.forEach { it.semanticAnalysisPhase2(diagnosis) }

            attributes.semanticAnalysisPhase2(diagnosis)
            annotations.semanticAnalysisPhase2(diagnosis)
            selfVariableForInitCode.semanticAnalysisPhase2(diagnosis)
            parameters.parameters.forEach { it.semanticAnalysisPhase2(diagnosis) }
            validateTypesOfHiddenMembersNotExposed(diagnosis)
            boundInitCode.semanticAnalysisPhase2(diagnosis)
            boundBody.semanticAnalysisPhase2(diagnosis)

            // done regardless of the nothrow attribute; if absent, the findings are used to decide whether it could be present
            val nothrowBoundary = NothrowViolationDiagnostic.SideEffectBoundary.Function(this)
            boundInitCode.setNothrow(nothrowBoundary)
            boundBody.setNothrow(nothrowBoundary)
        }
    }

    /**
     * The types of the member variables are checked there. But the constructor can be more visible than a member variable
     * it takes the initial value for.
     */
    private fun validateTypesOfHiddenMembersNotExposed(diagnosis: Diagnosis) {
        if (visibility.isStrictlyBroaderThan(classDef.visibility)) {
            // code that cannot see the class cannot call the constructor either
            return
        }
        for (parameter in parameters.parameters) {
            val member = classDef.resolveMemberVariable(parameter.name) ?: continue
            if (visibility.isPossiblyBroaderThan(member.visibility)) {
                parameter.typeAtDeclarationTime?.let {
                    it.validate(TypeUseSite.Irrelevant(it.span, this), diagnosis)
                }
            }
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        return seanHelper.phase3(diagnosis) {
            allTypeParameters.forEach { it.semanticAnalysisPhase3(diagnosis) }

            attributes.semanticAnalysisPhase3(diagnosis)
            annotations.semanticAnalysisPhase3(diagnosis)
            selfVariableForInitCode.semanticAnalysisPhase3(diagnosis)
            parameters.parameters.forEach { it.semanticAnalysisPhase3(diagnosis) }
            if (attributes.isDeclaredNothrow) {
                boundInitCode.semanticAnalysisPhase3(diagnosis)
                boundBody.semanticAnalysisPhase3(diagnosis)
            } else {
                diagnosis.doWithTransformedFindings(
                    { codeDiagnosis ->
                        boundInitCode.semanticAnalysisPhase3(codeDiagnosis)
                        boundBody.semanticAnalysisPhase3(codeDiagnosis)
                    },
                    ::replaceNothrowViolationsWithSuggestion,
                )
            }

            if (!boundBody.modifiedContext.getEphemeralState(CallFrameExit).isGuaranteedToReturnThrowOrTerminate) {
                val partialInitState = boundBody.modifiedContext.getEphemeralState(PartialObjectInitialization, selfVariableForInitCode)
                partialInitState.getUninitializedMembers(classDef).forEach {
                    diagnosis.add(ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic(it.entryDeclaration))
                }
            }
        }
    }

    /**
     * For a constructor not declared `nothrow`: nothrow violations are no problem, but the absence of any of them
     * means the declaration could be `nothrow`.
     */
    private fun replaceNothrowViolationsWithSuggestion(findings: Sequence<Diagnostic>): Sequence<Diagnostic> {
        val (nothrowViolations, otherFindings) = findings.partition { it is NothrowViolationDiagnostic }
        val canTellThatNothingThrows = nothrowViolations.isEmpty() && otherFindings.none { it.severity >= Diagnostic.Severity.ERROR }
        return if (canTellThatNothingThrows) {
            otherFindings.asSequence() + ConstructorCouldBeNothrowDiagnostic(this)
        } else {
            otherFindings.asSequence()
        }
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        attributes.visibility.validateAccessFrom(location, this, diagnosis)
    }

    private val backendIr by lazy {
        if (classDef.isCompiledElsewhere) {
            return@lazy IrDefaultConstructorImpl(this, null)
        }

        val initIr = ArrayList<IrExecutable>()
        initIr.add(IrUpdateSourceLocationStatementImpl(declaredAt))
        val selfTemporary = IrCreateTemporaryValueImpl(IrAllocateObjectExpressionImpl(classDef))
        initIr.add(selfTemporary)
        if (classDef === functionRootContext.swCtx.weak) {
            check(boundBody.isNoop) {
                "Additional init code in ${classDef.canonicalName} is not supported"
            }
            val referencedObjTemporary = IrCreateTemporaryValueImpl(
                IrVariableAccessExpressionImpl(parameters.parameters.single().backendIrDeclaration)
            )
            initIr.add(referencedObjTemporary)
            initIr.add(IrAssignmentStatementImpl(
                IrAssignmentStatementTargetClassFieldImpl(
                    classDef.memberVariables.single().field.toBackendIr(),
                    IrTemporaryValueReferenceImpl(selfTemporary)
                ),
                IrTemporaryValueReferenceImpl(referencedObjTemporary),
            ))
            initIr.add(IrRegisterWeakReferenceStatementImpl(
                classDef.memberVariables.single(),
                IrTemporaryValueReferenceImpl(selfTemporary),
                IrTemporaryValueReferenceImpl(referencedObjTemporary),
            ))
            initIr.addAll(typeParameterFieldInitIr(selfTemporary))
        } else {
            initIr.add(selfVariableForInitCode.backendIrDeclaration)
            initIr.add(
                IrAssignmentStatementImpl(
                    IrAssignmentStatementTargetVariableImpl(selfVariableForInitCode.backendIrDeclaration),
                    IrTemporaryValueReferenceImpl(selfTemporary),
                )
            )
            initIr.addAll(typeParameterFieldInitIr(selfTemporary))
            for (code in listOf(boundInitCode, boundBody)) {
                initIr.add(code.toBackendIrStatement())
                if (!code.modifiedContext.getEphemeralState(CallFrameExit).isGuaranteedToReturnThrowOrTerminate) {
                    // the member variables hold references of their own to what they were initialized with
                    initIr.addAll(code.modifiedContext.getFunctionDeferredCode().mapToBackendIrWithDebugLocations())
                }
            }
        }

        initIr.add(IrReturnStatementImpl(IrTemporaryValueReferenceImpl(selfTemporary)))

        IrDefaultConstructorImpl(
            this,
            IrCodeChunkImpl(initIr),
        )
    }

    /**
     * stores the runtime type information for each type parameter of the class into its field, see
     * [IrClass.typeParameterFields]. Must run before any other initialization code.
     */
    private fun typeParameterFieldInitIr(selfTemporary: IrCreateTemporaryValue): List<IrExecutable> {
        return classDef.typeParameterFields.flatMap { (parameter, field) ->
            val typeTemporary = IrCreateTemporaryValueImpl(IrReifiedTypeExpressionImpl(
                IrGenericTypeReferenceImpl(parameter.toBackendIr()) { parameter.bound.toBackendIr() },
                field.type.toBackendIr(),
            ))
            listOf(
                typeTemporary,
                IrAssignmentStatementImpl(
                    IrAssignmentStatementTargetClassFieldImpl(field.toBackendIr(), IrTemporaryValueReferenceImpl(selfTemporary)),
                    IrTemporaryValueReferenceImpl(typeTemporary),
                ),
            )
        }
    }

    override fun toBackendIr(): IrFunction = backendIr

    override fun toString() = canonicalName.toString()

    class ConstructorRootContext(
        typeRootContextWithAllCtorTypeParameters: CTContext,
        private val getClassDef: () -> BoundBaseType,
    ) : MutableExecutionScopedCTContext(typeRootContextWithAllCtorTypeParameters, true, true, ExecutionScopedCTContext.Repetition.EXACTLY_ONCE) {
        private val _mixins = mutableSetOf<BoundMixinStatement>()
        val mixins: Set<BoundMixinStatement> = Collections.unmodifiableSet(_mixins)

        override fun registerMixin(mixinStatement: BoundMixinStatement, type: BoundTypeReference, diagnosis: Diagnosis): ExecutionScopedCTContext.MixinRegistration {
            _mixins.add(mixinStatement)

            when (val repetition = mixinStatement.context.getRepetitionBehaviorRelativeTo(this)) {
                ExecutionScopedCTContext.Repetition.EXACTLY_ONCE -> {
                    // all good
                }
                else -> diagnosis.illegalMixinRepetition(mixinStatement, repetition)
            }

            return object : ExecutionScopedCTContext.MixinRegistration {
                private lateinit var field: BaseTypeField
                override fun obtainField(): BaseTypeField {
                    if (!this::field.isInitialized) {
                        field = getClassDef().allocateInternalField(type)
                    }

                    return field
                }

                override fun addDestructingAction(action: DestructorCodeGenerator) {
                    getClassDef().destructor?.addDestructingAction(action)
                }
            }
        }
    }
}

private class IrClassSimpleType(
    val classDef: BoundBaseType,
    override val mutability: IrTypeMutability,
) : IrSimpleType {
    override val isNullable = false
    override val baseType get() = classDef.toBackendIr()
    override fun asNullable(): IrSimpleType = IrSimpleTypeImpl(baseType, mutability, true)
    override fun toString(): String = independentToString()
}

private class IrDefaultConstructorImpl(
    private val ctor: BoundClassConstructor,
    /** null if compiled elsewhere */
    private val code: IrCodeChunk?,
) : IrConstructor {
    override val body: IrCodeChunk get() = code ?: throw InternalCompilerError("The code of $canonicalName is in another module")
    override val canonicalName = ctor.canonicalName
    override val parameters = ctor.parameters.parameters.map { it.backendIrDeclaration }
    override val typeParameters by lazy { ctor.declaredTypeParameters.map { it.toBackendIr() } }
    override val declaresReceiver = false
    override val returnType = IrClassSimpleType(ctor.classDef, IrTypeMutability.OWN)
    override val implementation = IrFunction.Implementation.EMERGE
    override val externalSymbolName: String? = null
    override val isNothrow = ctor.attributes.isDeclaredNothrow
    override val ownerBaseType get() = ctor.classDef.toBackendIr()
    override val declaredAt = ctor.declaredAt
}

private class IrAllocateObjectExpressionImpl(val classDef: BoundBaseType) : IrAllocateObjectExpression {
    init {
        require(classDef.kind == BoundBaseType.Kind.CLASS)
    }
    override val clazz: IrClass by lazy { classDef.toBackendIr() as IrClass }
    override val evaluatesTo = IrClassSimpleType(classDef, IrTypeMutability.OWN)
}

private class IrRegisterWeakReferenceStatementImpl(
    holderMemberVariable: BoundBaseTypeMemberVariable,
    weakObjectTemporary: IrTemporaryValueReference,
    referredObjectTemporary: IrTemporaryValueReference,
) : IrRegisterWeakReferenceStatement {
    override val referenceStoredIn = object : IrAssignmentStatement.Target.ClassField {
        override val objectValue = weakObjectTemporary
        override val field = holderMemberVariable.field.toBackendIr()
    }

    override val referredObject = referredObjectTemporary
}