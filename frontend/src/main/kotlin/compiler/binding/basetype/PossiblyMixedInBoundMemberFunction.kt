package compiler.binding.basetype

import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import compiler.InternalCompilerError
import compiler.binding.BoundMemberFunction
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.IrClassFieldAccessExpressionImpl
import compiler.binding.expression.IrDynamicDispatchFunctionInvocationImpl
import compiler.binding.expression.IrReturnStatementImpl
import compiler.binding.expression.IrVariableAccessExpressionImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.abstractInheritedFunctionNotImplemented
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrDelegatingMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrInheritedMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration

/**
 * This is used in [BoundBaseType.Kind.CLASS]es only, for [InheritedBoundMemberFunction]s where no matching
 * override is found. Once the classes constructor is analyzed, a mixin can be assigned to this function. If
 * no mixin is assigned, this will report an [AbstractInheritedFunctionNotImplementedReporting] in [semanticAnalysisPhase3].
 */
class PossiblyMixedInBoundMemberFunction(
    override val ownerBaseType: BoundBaseType,
    val inheritedFn: InheritedBoundMemberFunction,
) : BoundMemberFunction by inheritedFn {
    private var mixinRegistration: ExecutionScopedCTContext.MixinRegistration? = null
    fun assignMixin(mixinRegistration: ExecutionScopedCTContext.MixinRegistration) {
        if (this.mixinRegistration != null) {
            throw InternalCompilerError("Assigning two mixins to a single delegating function")
        }
        this.mixinRegistration = mixinRegistration
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        inheritedFn.semanticAnalysisPhase1(diagnosis)
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        inheritedFn.semanticAnalysisPhase2(diagnosis)
    }

    override val overrides: Set<InheritedBoundMemberFunction> = setOf(inheritedFn)

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        inheritedFn.semanticAnalysisPhase3(diagnosis)
        if (mixinRegistration == null) {
            diagnosis.abstractInheritedFunctionNotImplemented(ownerBaseType, inheritedFn.supertypeMemberFn)
        }
    }

    private val backendIr by lazy {
        val inheritedFnIr = inheritedFn.toBackendIr()
        val parametersIr = inheritedFnIr.parameters.map(::IrDelegatedMethodParameter)
        val field = mixinRegistration!!.obtainField()
        val fieldIr = field.toBackendIr()

        val mixinHostTypeIr = inheritedFn.ownerBaseType.irReadNotNullReference
        val selfTemporary = IrCreateTemporaryValueImpl(
            IrVariableAccessExpressionImpl(parametersIr.first(), mixinHostTypeIr),
        )
        val fieldValueTemporary = IrCreateTemporaryValueImpl(
            IrClassFieldAccessExpressionImpl(
                IrTemporaryValueReferenceImpl(selfTemporary),
                fieldIr,
                fieldIr.type,
            )
        )

        val parameterTemporaries = parametersIr.drop(1).map { paramIr ->
            IrCreateTemporaryValueImpl(IrVariableAccessExpressionImpl(paramIr))
        }
        val invocationExpr = IrCreateTemporaryValueImpl(IrDynamicDispatchFunctionInvocationImpl(
            IrTemporaryValueReferenceImpl(fieldValueTemporary),
            inheritedFn.supertypeMemberFn.toBackendIr(),
            listOf(IrTemporaryValueReferenceImpl(fieldValueTemporary)) + parameterTemporaries.map(::IrTemporaryValueReferenceImpl),
            emptyMap(),
            inheritedFn.supertypeMemberFn.computeTypeArgumentsByRootFunction(field.type, emptyMap(), ownerBaseType.declaration.declaredAt),
            inheritedFnIr.returnType,
            null,
        ))
        val returnStmt = IrReturnStatementImpl(IrTemporaryValueReferenceImpl(invocationExpr))

        IrDelegatingMemberFunctionImpl(
            inheritedFn.toBackendIr(),
            parametersIr,
            fieldIr,
            IrCodeChunkImpl(listOf(
                selfTemporary,
                fieldValueTemporary
            ) + parameterTemporaries + listOf(
                invocationExpr,
                returnStmt,
            )),
        )
    }

    private val compiledBackendIr by lazy { IrCompiledDelegatingMemberFunctionImpl(inheritedFn.toBackendIr()) }

    override fun toBackendIr(): IrMemberFunction {
        // if there was no mixin, compiling the module would have failed
        return if (ownerBaseType.isCompiledElsewhere) compiledBackendIr else backendIr
    }

    override fun toString() = "$inheritedFn by mixin $mixinRegistration"
}

private class IrDelegatingMemberFunctionImpl(
    val inheritedFn: IrInheritedMemberFunction,
    override val parameters: List<IrVariableDeclaration>,
    override val delegatesTo: IrClass.Field,
    override val body: IrCodeChunk,
) : IrDelegatingMemberFunction, IrMemberFunction by inheritedFn {
    override val superFunction = inheritedFn.superFunction
    override val supportsDynamicDispatch = true
    override val implementation = IrFunction.Implementation.EMERGE
    override val overrides = setOf(inheritedFn)
}

/** in a class that is compiled already */
private class IrCompiledDelegatingMemberFunctionImpl(
    val inheritedFn: IrInheritedMemberFunction,
) : IrDelegatingMemberFunction, IrMemberFunction by inheritedFn {
    override val superFunction = inheritedFn.superFunction
    override val supportsDynamicDispatch = true
    override val implementation = IrFunction.Implementation.EMERGE
    override val overrides = setOf(inheritedFn)
    override val delegatesTo: IrClass.Field get() = throw InternalCompilerError("The mixins of $canonicalName are not known in other modules")
    override val body: IrCodeChunk get() = throw InternalCompilerError("The code of $canonicalName is in another module")
}

private class IrDelegatedMethodParameter(
    private val parameterInInheritedFn: IrVariableDeclaration
) : IrVariableDeclaration by parameterInInheritedFn