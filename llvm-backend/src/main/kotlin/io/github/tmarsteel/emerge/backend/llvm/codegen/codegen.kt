package io.github.tmarsteel.emerge.backend.llvm.codegen

import io.github.tmarsteel.emerge.backend.GET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.SET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.ir.IrAllocateObjectExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrAssignmentStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrAtomInstanceExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseTypeReflectionExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrBooleanLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrBreakStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrCatchExceptionStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrClassFieldAccessExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrConditionalBranch
import io.github.tmarsteel.emerge.backend.api.ir.IrContinueStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateStrongReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrConvertOwnedValueExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrDeallocateObjectStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrDropStrongReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrDynamicDispatchFunctionInvocationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrExpressionSideEffectsStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrGenericTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrIdentityComparisonExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIfExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrImplicitEvaluationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIntegerLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrInvocationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIsNullExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrLoop
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrNotReallyAnExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNullInitializedArrayExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNullLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNumericComparisonExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrRegisterWeakReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrReifiedTypeExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrReturnStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.github.tmarsteel.emerge.backend.api.ir.IrStaticDispatchFunctionInvocationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrStringLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference
import io.github.tmarsteel.emerge.backend.api.ir.IrThrowStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrTryCatchExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType
import io.github.tmarsteel.emerge.backend.api.ir.IrUnreachableStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrUnregisterWeakReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrUpdateSourceLocationStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableAccessExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration
import io.github.tmarsteel.emerge.backend.api.ir.independentEquals
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer.Companion.autoBoxOrUnbox
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer.Companion.requireNotAutoboxed
import io.github.tmarsteel.emerge.backend.llvm.IrSimpleTypeImpl
import io.github.tmarsteel.emerge.backend.llvm.StateTackDelegate
import io.github.tmarsteel.emerge.backend.llvm.allDistinctSupertypesExceptAny
import io.github.tmarsteel.emerge.backend.llvm.autoboxer
import io.github.tmarsteel.emerge.backend.llvm.baseBaseType
import io.github.tmarsteel.emerge.backend.llvm.diScope
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmBooleanType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmConstant
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmIntegerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.PhiBucket
import io.github.tmarsteel.emerge.backend.llvm.dsl.buildConstantIn
import io.github.tmarsteel.emerge.backend.llvm.dsl.i1
import io.github.tmarsteel.emerge.backend.llvm.dsl.s16
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.dsl.s64
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.dsl.u16
import io.github.tmarsteel.emerge.backend.llvm.dsl.u32
import io.github.tmarsteel.emerge.backend.llvm.dsl.u64
import io.github.tmarsteel.emerge.backend.llvm.dsl.u8
import io.github.tmarsteel.emerge.backend.llvm.emitBreak
import io.github.tmarsteel.emerge.backend.llvm.emitContinue
import io.github.tmarsteel.emerge.backend.llvm.hasNothrowAbi
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArrayBaseType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArraySliceType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeBoolArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeBooleanArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType.Companion.member
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.abortOnException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.fallibleFailure
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS16ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS16ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS32ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS32ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS64ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS64ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS8ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS8ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeSWordArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeSWordArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU16ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU16ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU32ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU32ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU64ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU64ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU8ArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeU8ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordArrayCopyFn
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.PointerToAnyEmergeValue
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.ReifiedTypeValue
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.afterReferenceCreated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.afterReferenceDropped
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayAbstractFallibleGet
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayAbstractFallibleSet
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayAbstractPanicGet
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayAbstractPanicSet
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayNewDynamic
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arrayNewNullDynamic
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.arraySize
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.buildArraySlice
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.getDynamicCallAddress
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.inlinePanic
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.lowerReifiedType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.registerWeakReferenceToAnyValue
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.sWord
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.sliceBase
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.typeinfoPointerOf
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.unregisterWeakReferenceToAnyValue
import io.github.tmarsteel.emerge.backend.llvm.isNothing
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.llvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.llvmName
import io.github.tmarsteel.emerge.backend.llvm.llvmRef
import io.github.tmarsteel.emerge.backend.llvm.llvmType
import io.github.tmarsteel.emerge.backend.llvm.memberVariable
import io.github.tmarsteel.emerge.backend.llvm.receivesReifiedTypeArguments
import io.github.tmarsteel.emerge.backend.llvm.representativeComponent
import io.github.tmarsteel.emerge.backend.llvm.rootFunctionsBySignatureHash
import io.github.tmarsteel.emerge.backend.llvm.tackLateInitState
import io.github.tmarsteel.emerge.backend.llvm.tackState
import io.github.tmarsteel.emerge.common.EmergeConstants
import kotlin.properties.Delegates

internal sealed interface ExecutableResult {
    object ExecutionOngoing : ExecutableResult
}

internal sealed interface ExpressionResult : ExecutableResult {
    class Terminated(val termination: BasicBlockBuilder.Termination) : ExpressionResult
    class Value(val value: LlvmValue<*>) : ExpressionResult
}

/**
 * Is defined within the context of [IrTryCatchExpression.fallibleCode] providing the ability to
 * go to the [IrTryCatchExpression.catchpad] to the code in [IrInvocationExpression.landingpad]
 * through [IrCatchExceptionStatement]
 */
internal fun interface TryContext {
    /**
     * within a [IrInvocationExpression.landingpad], catches the exception and jumps to the handling code
     */
    fun jumpToCatchpad(exceptionPtr: LlvmValue<LlvmPointerType<out EmergeHeapAllocated>>): BasicBlockBuilder.Termination
}

/**
 * @param functionHasNothrowAbi see [hasNothrowAbi]
 */
internal fun BasicBlockBuilder<EmergeLlvmContext, LlvmType>.emitCode(
    code: IrExecutable,
    functionReturnType: IrType,
    functionHasNothrowAbi: Boolean,
    expressionResultUsed: Boolean,
    tryContext: TryContext?,
): ExecutableResult {
    when (code) {
        is IrCreateStrongReferenceStatement -> {
            code.reference.llvmValue.afterReferenceCreated(code.reference.type)
            return ExecutableResult.ExecutionOngoing
        }
        is IrDropStrongReferenceStatement -> {
            code.reference.declaration.llvmValue.afterReferenceDropped(code.reference.type)
            return ExecutableResult.ExecutionOngoing
        }
        is IrRegisterWeakReferenceStatement -> {
            requireNotAutoboxed(code.referredObject, "registering weak references")
            callIntrinsic(registerWeakReferenceToAnyValue, listOf(
                getPointerToStructMember(
                    code.referenceStoredIn.objectValue.declaration.llvmValue
                        .reinterpretAs(context.getReferenceSiteType(code.referenceStoredIn.objectValue.type)),
                    code.referenceStoredIn.field,
                ),
                code.referredObject.declaration.llvmValue,
            ))
            return ExecutableResult.ExecutionOngoing
        }
        is IrUnregisterWeakReferenceStatement -> {
            requireNotAutoboxed(code.referredObject, "unregistering weak references")
            callIntrinsic(unregisterWeakReferenceToAnyValue, listOf(
                getPointerToStructMember(
                    code.referenceStoredIn.objectValue.declaration.llvmValue
                        .reinterpretAs(context.getReferenceSiteType(code.referenceStoredIn.objectValue.type)),
                    code.referenceStoredIn.field,
                ),
                code.referredObject.declaration.llvmValue,
            ))
            return ExecutableResult.ExecutionOngoing
        }
        is IrCreateTemporaryValue -> {
            val valueResult = emitExpressionCode(
                code.value,
                functionReturnType,
                functionHasNothrowAbi,
                expressionResultUsed = true,
                tryContext,
            )
            return when (valueResult) {
                is ExpressionResult.Terminated -> valueResult
                is ExpressionResult.Value -> {
                    code.llvmValue = valueResult.value
                    ExecutableResult.ExecutionOngoing
                }
            }
        }
        is IrExpressionSideEffectsStatement -> {
            val expr = code.expression
            if (expr is IrImplicitEvaluationExpression) {
                return emitCode(
                    expr.code,
                    functionReturnType,
                    functionHasNothrowAbi,
                    expressionResultUsed = false,
                    tryContext,
                )
            } else {
                return emitExpressionCode(
                    expr,
                    functionReturnType,
                    functionHasNothrowAbi,
                    expressionResultUsed = false,
                    tryContext,
                )
            }
        }
        is IrCodeChunk -> {
            val resultAfterNonImplicitCode = code.components.asSequence()
                .take((code.components.size - 1).coerceAtLeast(0))
                .fold(ExecutableResult.ExecutionOngoing as ExecutableResult) { accResult, component ->
                    if (accResult !is ExpressionResult.Terminated) {
                        emitCode(
                            component,
                            functionReturnType,
                            functionHasNothrowAbi,
                            expressionResultUsed = false,
                            tryContext,
                        )
                    } else {
                        accResult
                    }
                }

            if (resultAfterNonImplicitCode is ExpressionResult.Terminated) {
                return resultAfterNonImplicitCode
            }

            return code.components.lastOrNull()?.let {
                emitCode(
                    it,
                    functionReturnType,
                    functionHasNothrowAbi,
                    expressionResultUsed,
                    tryContext,
                )
            }
                ?: ExecutableResult.ExecutionOngoing
        }
        is IrVariableDeclaration -> {
            val type = context.getReferenceSiteType(code.type)
            val diVariable = if (context.emitDebugInfo) createLocalVariableInCurrentScope(code.name, type.getDiType(diBuilder)) else null
            if (code.isSSA) {
                code.emitRead = {
                    throw CodeGenerationException("invalid IR - accessing SSA variable `${code.name}` before its assignment at ${currentDebugLocation()}")
                }
                code.emitWrite = { value ->
                    check(value.isLlvmAssignableTo(type)) {
                        "Cannot write a value of type ${value.type} into a variable of type $type"
                    }
                    code.emitRead = { value }
                    value.name = code.name
                    if (context.emitDebugInfo) {
                        check(diVariable != null)
                        dbg_value(value, diVariable, diBuilder.createExpression())
                    }
                }
            } else {
                val stackAllocation = alloca(
                    type,
                    forceEntryBlock = !code.isReAssignable,
                    code.name + "Ptr",
                )
                if (context.emitDebugInfo) {
                    check(diVariable != null)
                    dbg_declare(stackAllocation, diVariable, diBuilder.createExpression())
                }
                code.emitRead = {
                    stackAllocation.dereference(code.name)
                }
                code.emitWrite = { newValue ->
                    check(newValue.isLlvmAssignableTo(type)) {
                        "Cannot write a value of type ${newValue.type} into a variable of type $type"
                    }
                    store(newValue, stackAllocation)
                }
            }
            return ExecutableResult.ExecutionOngoing
        }
        is IrAssignmentStatement -> {
            val valueForAssignment: LlvmValue<*> = convertOwnedReference(code.value.declaration.llvmValue, code.value.declaration.type, code.target.type)

            when (val localTarget = code.target) {
                is IrAssignmentStatement.Target.Variable -> {
                    localTarget.declaration.emitWrite!!(this, valueForAssignment)
                }
                is IrAssignmentStatement.Target.ClassField -> {
                    // TODO: autoboxing
                    val memberPointer = getPointerToStructMember(
                        localTarget.objectValue.declaration.llvmValue
                            .reinterpretAs(context.getReferenceSiteType(localTarget.objectValue.type)),
                        localTarget.field,
                    )
                    store(valueForAssignment, memberPointer)
                }
            }
            return ExecutableResult.ExecutionOngoing
        }
        is IrReturnStatement -> {
            if (functionHasNothrowAbi && this@emitCode.llvmFunctionReturnType is LlvmVoidType) {
                return ExpressionResult.Terminated((this as BasicBlockBuilder<*, LlvmVoidType>).retVoid())
            }
            val rawReturnValue = convertOwnedReference(code.value.declaration.llvmValue, code.value.declaration.type, functionReturnType)
            val llvmValueToReturn = if (functionHasNothrowAbi) {
                rawReturnValue
            } else {
                val compoundReturnType = this@emitCode.llvmFunctionReturnType as EmergeFallibleCallResult<*>
                // if it's not a EmergeFallibleCallResult, something is seriously wrong; functionHasNothrowAbi shouldn't be true then
                if (compoundReturnType is EmergeFallibleCallResult.OfVoid) {
                    // returning from a Unit-returning function; no value, no exception
                    context.nullValue(PointerToAnyEmergeValue)
                } else {
                    compoundReturnType as EmergeFallibleCallResult.WithValue<LlvmType>
                    var compoundReturnValue = compoundReturnType.buildConstantIn(context) {
                        setNull(compoundReturnType.returnValue)
                        setNull(compoundReturnType.exceptionPtr)
                    } as LlvmValue<EmergeFallibleCallResult.WithValue<LlvmType>>
                    compoundReturnValue = insertValue(compoundReturnValue, rawReturnValue) { returnValue }
                    compoundReturnValue
                }
            }

            return ExpressionResult.Terminated(ret(llvmValueToReturn))
        }
        is IrThrowStatement -> {
            val exceptionPtr = code.throwable.declaration.llvmValue.reinterpretAs(PointerToAnyEmergeValue)
            if (tryContext != null && !code.ignoreLocalCatchBlock) {
                // throw inside a try-catch, jump directly to catch
                if (functionHasNothrowAbi) {
                    // verify that the catch can even do something about the exception
                    val isStaticallyASubtypeOfError = code.throwable.type
                        .findSimpleTypeBound().baseType
                        .allDistinctSupertypesExceptAny
                        .any { it.canonicalName == EmergeConstants.CoreModule.ERROR_TYPE_NAME }
                    if (isStaticallyASubtypeOfError) {
                        throw CodeGenerationException("illegal IR - throwing a subtype of error within a try-catch in a nothrow function")
                    }
                }
                return ExpressionResult.Terminated(tryContext.jumpToCatchpad(exceptionPtr))
            }

            if (functionHasNothrowAbi) {
                throw CodeGenerationException("${IrThrowStatement::class.simpleName} in a nothrow context!")
            }

            this as BasicBlockBuilder<EmergeLlvmContext, out EmergeFallibleCallResult<*>>
            return ExpressionResult.Terminated(fallibleFailure(exceptionPtr))
        }
        is IrCatchExceptionStatement -> {
            check(tryContext != null) {
                "illegal IR - ${IrCatchExceptionStatement::class.simpleName} with no landingpad context"
            }
            val exceptionReference = code.exceptionReference.declaration.llvmValue
            check(exceptionReference.type.isAssignableTo(PointerToAnyEmergeValue))
            return ExpressionResult.Terminated(tryContext.jumpToCatchpad(exceptionReference.reinterpretAs(PointerToAnyEmergeValue)))
        }
        is IrConditionalBranch -> {
            val conditionValue = code.condition.declaration.llvmValue
            check(conditionValue.type == LlvmBooleanType)
            @Suppress("UNCHECKED_CAST")
            conditionValue as LlvmValue<LlvmBooleanType>

            if (code.elseBranch == null) {
                conditionalBranch(
                    condition = conditionValue,
                    ifTrue = {
                        val thenBranchResult = emitCode(
                            code.thenBranch,
                            functionReturnType,
                            functionHasNothrowAbi,
                            expressionResultUsed = false,
                            tryContext,
                        )
                        (thenBranchResult as? ExpressionResult.Terminated)?.termination ?: concludeBranch()
                    }
                )
                return ExecutableResult.ExecutionOngoing
            }

            var thenTerminates = false
            var elseTerminates = false
            conditionalBranch(
                condition = conditionValue,
                ifTrue = {
                    val thenBranchResult = emitCode(
                        code.thenBranch,
                        functionReturnType,
                        functionHasNothrowAbi,
                        expressionResultUsed = false,
                        tryContext,
                    )
                    thenTerminates = thenBranchResult is ExpressionResult.Terminated
                    (thenBranchResult as? ExpressionResult.Terminated)?.termination ?: concludeBranch()
                },
                ifFalse = {
                    val elseBranchResult = emitCode(
                        code.elseBranch!!,
                        functionReturnType,
                        functionHasNothrowAbi,
                        expressionResultUsed = false,
                        tryContext,
                    )
                    elseTerminates = elseBranchResult is ExpressionResult.Terminated
                    (elseBranchResult as? ExpressionResult.Terminated)?.termination ?: concludeBranch()
                },
            )

            return if (thenTerminates && elseTerminates) {
                ExpressionResult.Terminated(unreachable())
            } else {
                ExecutableResult.ExecutionOngoing
            }
        }
        is IrLoop -> {
            loop {
                code.emitBreak = { this@loop.breakLoop() }
                code.emitContinue = { this@loop.loopContinue() }

                val bodyResult = emitCode(
                    code.body,
                    functionReturnType,
                    functionHasNothrowAbi,
                    false,
                    tryContext,
                )

                StateTackDelegate.reset(code, IrLoop::emitBreak)
                StateTackDelegate.reset(code, IrLoop::emitContinue)

                when (bodyResult) {
                    ExecutableResult.ExecutionOngoing,
                    is ExpressionResult.Value -> loopContinue()
                    is ExpressionResult.Terminated -> bodyResult.termination
                }
            }

            return ExecutableResult.ExecutionOngoing
        }
        is IrBreakStatement -> {
            return ExpressionResult.Terminated(code.fromLoop.emitBreak!!())
        }
        is IrContinueStatement -> {
            return ExpressionResult.Terminated(code.loop.emitContinue!!())
        }
        is IrDeallocateObjectStatement -> {
            // the reason boxes are not supported here because in the scope of IrDeallocateObjectStatement,
            // it is far too late to save the day. The self-parameter to the constructor will already get the wrong type
            // due to the boxing. Instead, the backend will ignore the destructor given by the frontend and just
            // insert its own, which calls free on its own terms and types
            requireNotAutoboxed(code.value, "deallocating")
            call(context.freeFunction, listOf(code.value.declaration.llvmValue))
            return ExecutableResult.ExecutionOngoing
        }
        is IrUpdateSourceLocationStatement -> {
            markSourceLocation(code.lineNumber, code.columnNumber)
            return ExecutableResult.ExecutionOngoing
        }
        is IrVariableDeclaration.Scope.Lexical.BeginMarker -> {
            check(code.scope.diScope == null)
            code.scope.diScope = createAndEnterLexicalScope()
            return ExecutableResult.ExecutionOngoing
        }
        is IrVariableDeclaration.Scope.Lexical.EndMarker -> {
            val scope = code.scope.diScope ?: throw CodeGenerationException("diScope not set for lexical block ${code.scope}")
            leaveLexicalScope(scope)
            return ExecutableResult.ExecutionOngoing
        }
        is IrUnreachableStatement -> {
            return ExpressionResult.Terminated(if (code.isProvablyUnreachable) {
                unreachable()
            } else {
                inlinePanic("unreachable code was reached at ${currentDebugLocation()}")
            })
        }
    }
}

/**
 * @param functionHasNothrowAbi see [hasNothrowAbi]
 */
internal fun BasicBlockBuilder<EmergeLlvmContext, LlvmType>.emitExpressionCode(
    expression: IrExpression,
    functionReturnType: IrType,
    functionHasNothrowAbi: Boolean,
    expressionResultUsed: Boolean,
    tryContext: TryContext?,
): ExpressionResult {
    when (expression) {
        is IrStringLiteralExpression -> {
            return ExpressionResult.Value(
                context.emergeStringLiteral(expression.utf8Bytes)
            )
        }
        is IrClassFieldAccessExpression -> {
            if (expression.baseBaseType.canonicalName.toString() == "emerge.core.Array") {
                if (expression.memberVariable?.name == "size") {
                    val memberValue = callIntrinsic(arraySize, listOf(expression.base.declaration.llvmValue))
                    return ExpressionResult.Value(
                        autoBoxOrUnbox(memberValue, IrSimpleTypeImpl(context.rawUWordClazz, IrTypeMutability.IMMUTABLE, false), expression.evaluatesTo)
                    )
                }
            }

            expression.base.type.autoboxer?.let { autoboxer ->
                if (autoboxer.isAccessingIntoTheBox(context, expression)) {
                    val rewrittenValue = autoboxer.rewriteAccessIntoTheBox( expression)
                    return ExpressionResult.Value(rewrittenValue)
                }
            }
            val memberPointer = getPointerToStructMember(
                expression.base.declaration.llvmValue
                    .reinterpretAs(context.getReferenceSiteType(expression.base.type)),
                expression.field,
            )
            val memberValue = autoBoxOrUnbox(memberPointer.dereference(), expression.field.type, expression.evaluatesTo)
            return ExpressionResult.Value(memberValue)
        }
        is IrAllocateObjectExpression -> {
            expression.clazz.autoboxer?.let { autoboxer ->
                require(autoboxer !is Autoboxer.PrimitiveType) { "Cannot allocate a valuetype on the heap (encountered ${expression.clazz})"}
            }
            return ExpressionResult.Value(
                expression.clazz.llvmType.allocateUninitializedDynamicObject(this),
            )
        }
        is IrInvocationExpression -> {
            val argumentBoxes = ArrayList<LlvmValue<*>>()
            // owned for the duration of the call only
            val reifiedTypeArguments = ArrayList<ReifiedTypeValue>()
            fun reifiedTypeArgument(type: IrType): ReifiedTypeValue {
                val value = lowerReifiedType(type)
                reifiedTypeArguments.add(value)
                return value
            }
            /** the hidden arguments carrying the runtime type information for the type parameters of the callee */
            fun hiddenArguments(callee: IrFunction, typeArguments: Map<String, IrType>): List<LlvmValue<*>> {
                if (!callee.receivesReifiedTypeArguments) {
                    return emptyList()
                }
                return callee.typeParameters.map { parameter ->
                    val type = typeArguments[parameter.name]
                        ?: throw CodeGenerationException("No type argument for ${parameter.name} in the invocation of ${callee.canonicalName} at ${currentDebugLocation()}")
                    reifiedTypeArgument(type)
                }
            }
            fun prepareArgument(argument: IrTemporaryValueReference, parameterType: IrType): LlvmValue<*> {
                // the LLVM value is in the representation of the declared type, which may differ from argument.type
                val conversion = Autoboxer.convert(argument.declaration.llvmValue, argument.declaration.type, parameterType)
                if (conversion is Autoboxer.Conversion.Boxed) {
                    // a box that exists for the duration of the call only, unless the callee keeps a reference to it
                    argumentBoxes.add(conversion.value)
                }
                return conversion.value
            }

            var calledFunction: IrFunction = expression.function
            val callInstruction = when (expression) {
                is IrStaticDispatchFunctionInvocationExpression -> {
                    var overridenCallInstruction: LlvmValue<*>? = null
                    // optimized array accessors
                    if ((expression.function as? IrMemberFunction)?.ownerBaseType?.canonicalName?.toString() == "emerge.core.Array") {
                        val override = ArrayDispatchOverride.findFor(expression, context)
                        when (override) {
                            is ArrayDispatchOverride.InvokeVirtual -> {
                                val arguments = expression.arguments.zip(expression.function.parameters)
                                    .map { (argument, parameter) -> prepareArgument(argument, parameter.type) }
                                @Suppress("UNCHECKED_CAST")
                                val addr = callIntrinsic(
                                    getDynamicCallAddress, listOf(
                                        (arguments.first() as LlvmValue<EmergeArraySliceType>).sliceBase,
                                        context.uWord(override.hash),
                                    )
                                )
                                overridenCallInstruction = call(addr, override.fnType, arguments)
                            }

                            is ArrayDispatchOverride.InvokeIntrinsic -> {
                                // IMPORTANT! this deliberately doesn't box the arguments to the parameter types because
                                // that would box primitives in exactly a situation where that shouldn't happen.
                                // The exception is the element being stored: the intrinsic takes it in the representation
                                // of the element type of the array object (raw for value arrays, boxed for reference arrays),
                                // which may differ from the representation of the argument (e.g. a S32 or an array slice
                                // stored into an Array<Any>).
                                val intrinsic = context.registerIntrinsic(override.intrinsic)
                                val arguments = expression.arguments.zip(intrinsic.type.parameterTypes)
                                    .mapIndexed { index, (argument, llvmParameterType) ->
                                        val elementArgument = override.elementArgument
                                        val value = if (elementArgument != null && elementArgument.first == index) {
                                            prepareArgument(argument, elementArgument.second)
                                        } else {
                                            autoBoxOrUnbox(argument, argument.type)
                                        }
                                        if (llvmParameterType == EmergeArraySliceType && value.type != EmergeArraySliceType) {
                                            // e.g. a null literal stored into an Array<Array<..>?>
                                            Autoboxer.ArraySlice.unbox(value)
                                        } else {
                                            value
                                        }
                                    }
                                val createdElementTypeArguments = override.createdElementType?.let { listOf(reifiedTypeArgument(it)) } ?: emptyList()
                                overridenCallInstruction = call(intrinsic, arguments + createdElementTypeArguments)
                            }

                            is ArrayDispatchOverride.InvokeDynamicNew -> {
                                val (sizeArgument, initialValueArgument) = expression.arguments
                                val initialValueParameter = expression.function.parameters[1]
                                overridenCallInstruction = callIntrinsic(arrayNewDynamic, listOf(
                                    autoBoxOrUnbox(sizeArgument, sizeArgument.type),
                                    // the parameter is of type T, so this boxes the value
                                    prepareArgument(initialValueArgument, initialValueParameter.type),
                                    reifiedTypeArgument(override.elementType),
                                ))
                            }

                            is ArrayDispatchOverride.InvokeDynamicEmpty -> {
                                val arrayPtr = callIntrinsic(arrayNewNullDynamic, listOf(
                                    context.uWord(0u),
                                    reifiedTypeArgument(override.elementType),
                                ))
                                overridenCallInstruction = buildArraySlice(arrayPtr, context.uWord(0u), context.uWord(0u))
                            }

                            else -> {}
                        }
                    }

                    if (overridenCallInstruction != null) {
                        overridenCallInstruction
                    } else {
                        // general handling
                        val llvmFunction = expression.function.llvmRef
                            ?: throw CodeGenerationException(
                                "Missing implementation for ${expression.function.canonicalName}; mangled name: ${expression.function.llvmName}"
                            )
                        call(
                            llvmFunction,
                            expression.arguments.zip(expression.function.parameters)
                                .map { (argument, parameter) -> prepareArgument(argument, parameter.type) } + hiddenArguments(expression.function, expression.typeArgumentsAtCallSite),
                        )
                    }
                }

                is IrDynamicDispatchFunctionInvocationExpression -> {
                    val (signatureHash, rootFn) = expression.function.rootFunctionsBySignatureHash.entries.first()
                    calledFunction = rootFn
                    val argumentsForInvocation = expression.arguments.zip(rootFn.parameters)
                        .map { (argument, parameter) -> prepareArgument(argument, parameter.type) }

                    val dispatchOn = if (expression.dispatchOn.declaration === expression.arguments.first().declaration) {
                        argumentsForInvocation.first()
                    } else {
                        expression.dispatchOn.declaration.llvmValue
                    }
                    val targetAddr = callIntrinsic(
                        getDynamicCallAddress, listOf(
                            dispatchOn,
                            context.uWord(signatureHash),
                        )
                    )
                    context.registerFunction(rootFn)
                    // the slot has the signature of rootFn, which can have type parameters that expression.function lacks
                    val rootTypeArguments = expression.typeArgumentsByRootFunction[rootFn]
                        ?: throw CodeGenerationException("No type arguments for ${rootFn.canonicalName} in the invocation of ${expression.function.canonicalName} at ${currentDebugLocation()}")
                    call(targetAddr, rootFn.llvmFunctionType, argumentsForInvocation + hiddenArguments(rootFn, rootTypeArguments))
                }
            }

            for (box in argumentBoxes) {
                @Suppress("UNCHECKED_CAST")
                // boxing a null array results in a null pointer
                (box.reinterpretAs(PointerToAnyEmergeValue)).afterReferenceDropped(isNullable = true)
            }
            for (reifiedType in reifiedTypeArguments) {
                reifiedType.afterReferenceDropped(isNullable = false)
            }

            val rawNonThrowableReturnValue = when {
                callInstruction.type is EmergeFallibleCallResult<*> -> {
                    // not checking functionHasNothrowAbi here, because it will turn into a panic at runtime if it's a nothrow context
                    @Suppress("UNCHECKED_CAST") // implied by !hasNothrowAbi
                    (callInstruction as LlvmValue<EmergeFallibleCallResult<LlvmType>>).abortOnException { exceptionPtr ->
                        if (expression.landingpad == null) {
                            return@abortOnException propagateOrPanic(exceptionPtr)
                        }
                        val invocationLandingpad = expression.landingpad!!
                        invocationLandingpad.throwableVariable.emitRead = { exceptionPtr }
                        invocationLandingpad.throwableVariable.emitWrite = {
                            throw CodeGenerationException("Cannot write to exception variables in landingpads or catchpads!")
                        }
                        val landingpadResult = emitCode(
                            invocationLandingpad.code,
                            functionReturnType,
                            functionHasNothrowAbi,
                            expressionResultUsed,
                            tryContext,
                        )

                        check(landingpadResult is ExpressionResult.Terminated) {
                            "illegal IR - landingpad does not terminate. It should either catch or rethrow"
                        }
                        landingpadResult.termination
                    }
                }
                else -> callInstruction
            }

            // Plain Unit has no LLVM return value. Unit? does, and its null must not be replaced by the Unit singleton.
            val returnValueOrUnit = if (rawNonThrowableReturnValue.type == LlvmVoidType) {
                context.pointerToUnitInstance
            } else {
                rawNonThrowableReturnValue
            }

            val autoboxedReturnValue = convertOwnedReference(returnValueOrUnit, calledFunction.returnType, expression.evaluatesTo)

            return ExpressionResult.Value(autoboxedReturnValue)
        }
        is IrVariableAccessExpression -> {
            val value = expression.variable.emitRead!!()
            if (expression.evaluatesTo.independentEquals(expression.variable.type)) {
                return ExpressionResult.Value(value)
            }

            // the frontend has refined the type of the variable at this point (e.g. a smart-cast); the value is
            // in the representation of the declared type
            val converted = autoBoxOrUnbox(value, expression.variable.type, expression.evaluatesTo)
                .reinterpretAs(context.getReferenceSiteType(expression.evaluatesTo))
            return ExpressionResult.Value(converted)
        }
        is IrIntegerLiteralExpression,
        is IrBooleanLiteralExpression,
        is IrNullLiteralExpression -> return ExpressionResult.Value(context.literalConstant(expression)!!)
        is IrNullInitializedArrayExpression -> {
            val elementCount = context.uWord(expression.size)
            val arrayType = context.getArrayObjectType(expression.evaluatesTo)
            val reifiedElementType = lowerReifiedType(expression.elementType)
            val arrayPtr: LlvmValue<LlvmPointerType<*>> = if (arrayType is EmergeArrayType<*>) {
                callIntrinsic(arrayType.constructorOfNullEntries, listOf(elementCount, reifiedElementType))
            } else {
                callIntrinsic(arrayNewNullDynamic, listOf(elementCount, reifiedElementType))
            }
            reifiedElementType.afterReferenceDropped(isNullable = false)
            return ExpressionResult.Value(buildArraySlice(arrayPtr, context.uWord(0u), elementCount))
        }
        is IrIfExpression -> {
            val conditionValue = expression.condition.declaration.llvmValue
            check(conditionValue.type === LlvmBooleanType)
            @Suppress("UNCHECKED_CAST")
            conditionValue as LlvmValue<LlvmBooleanType>

            if (expression.elseBranch == null) {
                conditionalBranch(
                    condition = conditionValue,
                    ifTrue = thenBranch@{
                        val branchCodeResult = this@thenBranch.emitCode(
                            expression.thenBranch.code,
                            functionReturnType,
                            functionHasNothrowAbi,
                            expressionResultUsed = false,
                            tryContext,
                        )
                        (branchCodeResult as? ExpressionResult.Terminated)?.termination ?: concludeBranch()
                    }
                )
                return ExpressionResult.Value(context.pointerToUnitInstance)
            }

            val expressionResultLlvmType = context.getReferenceSiteType(expression.evaluatesTo)
            val valueBucket = if (expressionResultUsed) PhiBucket(expressionResultLlvmType) else null

            val thenEmitter = IfElseExprBranchEmitter(expression.thenBranch, valueBucket, functionHasNothrowAbi, functionReturnType, tryContext)
            val elseEmitter = IfElseExprBranchEmitter(expression.elseBranch!!, valueBucket, functionHasNothrowAbi, functionReturnType, tryContext)

            conditionalBranch(
                condition = conditionValue,
                ifTrue = thenEmitter.generatorFn,
                ifFalse = elseEmitter.generatorFn,
            )

            if (thenEmitter.branchResult is ExpressionResult.Terminated && elseEmitter.branchResult is ExpressionResult.Terminated) {
                return ExpressionResult.Terminated(unreachable())
            }

            return if (expressionResultUsed) {
                ExpressionResult.Value(valueBucket!!.buildPhi())
            } else {
                ExpressionResult.Value(context.poisonValue(expressionResultLlvmType))
            }
        }
        is IrConvertOwnedValueExpression -> {
            // the LLVM value is in the representation of the declared type, which may differ from expression.value.type
            val original = expression.value.declaration
            return ExpressionResult.Value(convertOwnedReference(original.llvmValue, original.type, expression.evaluatesTo))
        }
        is IrNumericComparisonExpression -> {
            val operandType = expression.lhs.type.findSimpleTypeBound().baseType
            if (operandType.canonicalName.simpleName in setOf("F32", "F64")) {
                TODO("floating point comparison not implemented yet")
            }

            val isSigned = operandType.canonicalName.simpleName.startsWith('S')
            val llvmPredicate = when (expression.predicate) {
                IrNumericComparisonExpression.Predicate.GREATER_THAN -> if (isSigned) {
                    LlvmIntPredicate.SIGNED_GREATER_THAN
                } else {
                    LlvmIntPredicate.UNSIGNED_GREATER_THAN
                }
                IrNumericComparisonExpression.Predicate.GREATER_THAN_OR_EQUAL -> if (isSigned) {
                    LlvmIntPredicate.SIGNED_GREATER_THAN_OR_EQUAL
                } else {
                    LlvmIntPredicate.UNSIGNED_GREATER_THAN_OR_EQUAL
                }
                IrNumericComparisonExpression.Predicate.LESS_THAN -> if (isSigned) {
                    LlvmIntPredicate.SIGNED_LESS_THAN
                } else {
                    LlvmIntPredicate.UNSIGNED_LESS_THAN
                }
                IrNumericComparisonExpression.Predicate.LESS_THAN_OR_EQUAL -> if (isSigned) {
                    LlvmIntPredicate.SIGNED_LESS_THAN_OR_EQUAL
                } else {
                    LlvmIntPredicate.UNSIGNED_LESS_THAN_OR_EQUAL
                }
                IrNumericComparisonExpression.Predicate.EQUAL -> LlvmIntPredicate.EQUAL
            }

            @Suppress("UNCHECKED_CAST")
            val lhsValue = expression.lhs.declaration.llvmValue as LlvmValue<LlvmIntegerType>
            @Suppress("UNCHECKED_CAST")
            val rhsValue = expression.rhs.declaration.llvmValue as LlvmValue<LlvmIntegerType>
            
            val result = icmp(lhsValue, llvmPredicate, rhsValue)
            return ExpressionResult.Value(result)
        }
        is IrIsNullExpression -> {
            if (!expression.nullableValue.type.isNullable) {
                return ExpressionResult.Value(context.i1(false))
            }

            val llvmValue = expression.nullableValue.declaration.llvmValue
            if (llvmValue.type == EmergeArraySliceType) {
                @Suppress("UNCHECKED_CAST")
                return ExpressionResult.Value(isNull((llvmValue as LlvmValue<EmergeArraySliceType>).sliceBase))
            }

            // because the type is nullable, it is guaranteed that it is a boxed version of a possibly boxable type
            // hence it is guaranteed that nullableValue holds a pointer
            check(llvmValue.type is LlvmPointerType<*>)
            @Suppress("UNCHECKED_CAST")
            llvmValue as LlvmValue<LlvmPointerType<*>>

            return ExpressionResult.Value(isNull(llvmValue))
        }
        is IrAtomInstanceExpression -> {
            return ExpressionResult.Value(context.getAtomInstance(expression.atom))
        }
        is IrIdentityComparisonExpression -> {
            // the frontend guarantees references, which are pointers; a nullable one is null or points to an object
            val lhsValue = expression.lhs.declaration.llvmValue
            val rhsValue = expression.rhs.declaration.llvmValue
            check(lhsValue.type is LlvmPointerType<*> && rhsValue.type is LlvmPointerType<*>) {
                "identity comparison of non-references at ${expression.lhs.declaration}: ${lhsValue.type}, ${rhsValue.type}"
            }

            return ExpressionResult.Value(isEq(
                lhsValue.reinterpretAs(PointerToAnyEmergeValue),
                rhsValue.reinterpretAs(PointerToAnyEmergeValue),
            ))
        }
        is IrBaseTypeReflectionExpression -> {
            check(expression.evaluatesTo.autoboxer == Autoboxer.ReflectionBaseType)
            return ExpressionResult.Value(context.typeinfoPointerOf(expression.baseType))
        }
        is IrReifiedTypeExpression -> {
            return ExpressionResult.Value(lowerReifiedType(expression.type))
        }
        is IrTryCatchExpression -> {
            val tryCatchResultLlvmType = context.getReferenceSiteType(expression.evaluatesTo, false)
            val resultBucket = if (expressionResultUsed) PhiBucket(tryCatchResultLlvmType) else null
            val exceptionBucket = PhiBucket(PointerToAnyEmergeValue)
            var fallibleCodeAlwaysTerminates: Boolean by Delegates.notNull()
            var catchpadAlwaysTerminates: Boolean by Delegates.notNull()
            unsafeBranch(
                prepare = fallible@{
                    val fallibleExprResult = emitExpressionCode(
                        expression.fallibleCode,
                        functionReturnType,
                        functionHasNothrowAbi,
                        expressionResultUsed,
                        tryContext = { exceptionPtr ->
                            exceptionBucket.setBranchResult(exceptionPtr)
                            jumpToUnsafeBranch()
                        }
                    )
                    return@fallible when (fallibleExprResult) {
                        is ExpressionResult.Terminated -> {
                            fallibleCodeAlwaysTerminates = true
                            fallibleExprResult.termination
                        }
                        is ExpressionResult.Value -> {
                            fallibleCodeAlwaysTerminates = false
                            resultBucket?.setBranchResultOrPoison(fallibleExprResult.value, expression.fallibleCode.evaluatesTo)
                            skipUnsafeBranch()
                        }
                    }
                },
                branchBlockName = "catchpad",
                branch = catchpad@{
                    val catchpadResult = if (exceptionBucket.hasAnyResults) {
                        val exceptionPtr = exceptionBucket.buildPhi()
                        expression.throwableVariable.emitRead = { exceptionPtr }
                        expression.throwableVariable.emitWrite = {
                            throw CodeGenerationException("Cannot write to the exception variable of a catch")
                        }
                        emitExpressionCode(
                            expression.catchpad,
                            functionReturnType,
                            functionHasNothrowAbi,
                            expressionResultUsed,
                            tryContext,
                        )
                    } else {
                        // catchpad is never reached
                        ExpressionResult.Terminated(unreachable())
                    }

                    return@catchpad when (catchpadResult) {
                        is ExpressionResult.Terminated -> {
                            catchpadAlwaysTerminates = true
                            catchpadResult.termination
                        }
                        is ExpressionResult.Value -> {
                            catchpadAlwaysTerminates = false
                            resultBucket?.setBranchResultOrPoison(catchpadResult.value, expression.catchpad.evaluatesTo)
                            concludeBranch()
                        }
                    }
                },
                resumeBlockName = "after_catch",
            )

            if (fallibleCodeAlwaysTerminates && catchpadAlwaysTerminates) {
                return ExpressionResult.Terminated(unreachable())
            }

            return ExpressionResult.Value(
                resultBucket?.buildPhi() ?: context.poisonValue(tryCatchResultLlvmType)
            )
        }
        is IrImplicitEvaluationExpression -> {
            val result = emitCode(
                expression.code,
                functionReturnType,
                functionHasNothrowAbi,
                expressionResultUsed,
                tryContext,
            )
            return when (result) {
                is ExecutableResult.ExecutionOngoing,
                is ExpressionResult.Value -> ExpressionResult.Value(autoBoxOrUnbox(expression.implicitValue, expression.implicitValue.type))
                is ExpressionResult.Terminated -> result
            }
        }
        is IrNotReallyAnExpression -> throw CodeGenerationException("Cannot emit expression evaluation code for an ${expression::class.simpleName}")
    }
}

internal fun BasicBlockBuilder<EmergeLlvmContext, LlvmType>.emitIsNull(
    value: IrTemporaryValueReference,
): LlvmValue<LlvmBooleanType> {
    if (!value.type.isNullable) {
        return context.i1(false)
    }

    return isNull(
        value.declaration.llvmValue
            .reinterpretAs(PointerToAnyEmergeValue)
    )
}

/**
 * The IR guarantees that the branches of an expression evaluate to the type of that expression, so there is nothing to
 * convert here; [PhiBucket.setBranchResult] verifies that the representations match. The exception are branches that
 * never complete, these don't have a value.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
private fun <R : LlvmType> PhiBucket<R>.setBranchResultOrPoison(value: LlvmValue<*>, irType: IrType) {
    if (value.type is LlvmVoidType || (!irType.isNullable && (irType as? IrSimpleType)?.baseType?.isNothing == true)) {
        setBranchResult(builder.context.poisonValue(type))
        return
    }

    @Suppress("UNCHECKED_CAST") // verified by setBranchResult
    setBranchResult(value as LlvmValue<R>)
}

private class IfElseExprBranchEmitter<R : LlvmType>(
    val branchCode: IrImplicitEvaluationExpression,
    val valueStorage: PhiBucket<R>?,
    val functionHasNothrowAbi: Boolean,
    val functionReturnType: IrType,
    val tryContext: TryContext?,
) {
    lateinit var branchResult: ExecutableResult
        private set

    val generatorFn: BasicBlockBuilder.Branch<EmergeLlvmContext, LlvmType>.() -> BasicBlockBuilder.Termination = {
        val localBranchResult = emitExpressionCode(
            branchCode,
            this@IfElseExprBranchEmitter.functionReturnType,
            functionHasNothrowAbi,
            expressionResultUsed = valueStorage != null,
            tryContext,
        )
        branchResult = localBranchResult
        when (localBranchResult) {
            is ExpressionResult.Value -> {
                valueStorage?.setBranchResultOrPoison(localBranchResult.value, branchCode.evaluatesTo)
                concludeBranch()
            }
            is ExpressionResult.Terminated -> localBranchResult.termination
        }
    }
}

// TODO: move IR amendments to ir_amendments.kt

/**
 * for locals: loads from the alloca'd location
 * for globals: loads from the result of LLVM.LLVMAddGlobal
 * for parameters: result of LLVM.LLVMGetParam
 */
internal var IrVariableDeclaration.emitRead: (BasicBlockBuilder<EmergeLlvmContext, *>.() -> LlvmValue<LlvmType>)? by tackState { null }

/**
 * for locals: stores to the alloca'd location
 * for globals: stores to the result of LLVM.LLVMAddGlobal
 * for parameters: throws an exception
 */
internal var IrVariableDeclaration.emitWrite: (BasicBlockBuilder<EmergeLlvmContext, *>.(v: LlvmValue<LlvmType>) -> Unit)? by tackState { null }

internal var IrCreateTemporaryValue.llvmValue: LlvmValue<LlvmType> by tackLateInitState()

private fun BasicBlockBuilder<EmergeLlvmContext, LlvmType>.getPointerToStructMember(
    structPointer: LlvmValue<*>,
    member: IrClass.Field
): LlvmValue<LlvmPointerType<LlvmType>> {
    check(structPointer.type is LlvmPointerType<*>)
    @Suppress("UNCHECKED_CAST")
    structPointer as LlvmValue<LlvmPointerType<LlvmType>>

    check(structPointer.type.pointed is EmergeClassType) {
        "cannot create a pointer to a member on this value; expected a pointer to an ${EmergeClassType::class.simpleName} but got ${structPointer.type}"
    }
    @Suppress("UNCHECKED_CAST")
    return getelementptr(structPointer as LlvmValue<LlvmPointerType<EmergeClassType>>)
        .member(member)
        .get()
}

/**
 * Like [autoBoxOrUnbox], for a [value] that holds a reference owned by the code receiving the converted value. The
 * ownership moves to the converted value. An `emerge.platform.ArrayBox` and a slice reference the array object
 * independently, so that needs adjustments in both directions; a primitive value doesn't reference anything.
 */
context(builder: BasicBlockBuilder<EmergeLlvmContext, *>)
internal fun convertOwnedReference(value: LlvmValue<*>, fromType: IrType, toType: IrType): LlvmValue<*> {
    val conversion = Autoboxer.convert(value, fromType, toType)
    @Suppress("UNCHECKED_CAST")
    when (conversion) {
        is Autoboxer.Conversion.NotNeeded -> {}
        is Autoboxer.Conversion.Boxed -> {
            (value as LlvmValue<LlvmType>).afterReferenceDropped(fromType)
        }
        is Autoboxer.Conversion.Unboxed -> {
            (conversion.value as LlvmValue<LlvmType>).afterReferenceCreated(toType)
            value.reinterpretAs(PointerToAnyEmergeValue).afterReferenceDropped(isNullable = fromType.isNullable)
        }
    }

    return conversion.value
}

// todo: move to utils package
internal fun IrType.findSimpleTypeBound(): IrSimpleType {
    var carry: IrType = this
    while (carry !is IrSimpleType) {
        carry = when (carry) {
            is IrParameterizedType -> carry.simpleType
            is IrGenericTypeReference -> carry.effectiveBound
            is IrIntersectionType -> carry.representativeComponent
                ?: throw CodeGenerationException("The intersection type $carry has no simple type bound")
            is IrUnionType -> throw CodeGenerationException("The union type $carry has no simple type bound")
            else -> error("how the hell did this happen??")
        }
    }

    return carry
}

/** `Array.new(size, initialValue)` */
private val IrFunction.isArrayNew: Boolean get() = isStaticArrayFunction && canonicalName.simpleName == "new" && parameters.size == 2
/** `Array.empty()` */
private val IrFunction.isArrayEmpty: Boolean get() = isStaticArrayFunction && canonicalName.simpleName == "empty" && parameters.isEmpty()

private val IrFunction.isStaticArrayFunction: Boolean
    get() = this is IrMemberFunction && !declaresReceiver && ownerBaseType.canonicalName == EmergeConstants.CoreModule.ARRAY_TYPE_NAME

/**
 * Whether there is an [ArrayDispatchOverride] for every invocation of this function, so that it doesn't need an
 * implementation of its own.
 */
internal val IrFunction.isAlwaysReplacedOnInvocation: Boolean get() = isArrayNew || isArrayEmpty

private sealed interface ArrayDispatchOverride {
    /** there is no override, the regular approach works */
    object None : ArrayDispatchOverride
    /**
     * invoke this intrinsic instead
     * @param elementArgument if the intrinsic takes an element to store into the array: the index of that argument
     * and the element type of the array, which the argument has to be converted to (see [Autoboxer.autoBoxOrUnbox]).
     */
    class InvokeIntrinsic(
        val intrinsic: KotlinLlvmFunction<EmergeLlvmContext, *>,
        val elementArgument: Pair<Int, IrType>? = null,
        /** if the intrinsic creates an array: the element type, passed as the trailing argument as a runtime `Type` */
        val createdElementType: IrType? = null,
    ) : ArrayDispatchOverride
    /** invoke a virtual function dispatched on the array object */
    class InvokeVirtual(val hash: ULong, val fnType: LlvmFunctionType<*>) : ArrayDispatchOverride
    /** `Array.new` where the layout of the array object is only known at runtime, from the runtime type of [elementType] */
    class InvokeDynamicNew(val elementType: IrType) : ArrayDispatchOverride
    class InvokeDynamicEmpty(val elementType: IrType) : ArrayDispatchOverride

    companion object {
        /**
         * on a method invocation on an array, this method determines whether the invocation is an access that can be
         * optimized; and if so, how
         */
        fun findFor(invocation: IrStaticDispatchFunctionInvocationExpression, context: EmergeLlvmContext): ArrayDispatchOverride {
            return if (invocation.function.declaresReceiver) {
                findForInstanceFunction(invocation, context)
            } else {
                findForStaticFunction(invocation, context)
            }
        }

        private fun findForInstanceFunction(invocation: IrStaticDispatchFunctionInvocationExpression, context: EmergeLlvmContext): ArrayDispatchOverride {
            if (invocation.function.implementation != IrFunction.Implementation.INTRINSIC) {
                // only the intrinsic accessors are optimized, e.g. not getAtIndex(UWordRange)
                return None
            }
            val fnName = invocation.function.canonicalName.simpleName
            val nParams = invocation.function.parameters.size
            val accessor = when {
                fnName == GET_AT_INDEX_FN_NAME && nParams == 2 -> ArrayAccessor.GET_FALLIBLE
                fnName == SET_AT_INDEX_FN_NAME && nParams == 3 -> ArrayAccessor.SET_FALLIBLE
                fnName == "getOrPanic" && nParams == 2 -> ArrayAccessor.GET_PANIC
                fnName == "setOrPanic" && nParams == 3 -> ArrayAccessor.SET_PANIC
                else -> return None
            }

            val receiverType = invocation.arguments.first().type
            return when (val arrayType = context.getArrayObjectType(receiverType)) {
                is EmergeArrayType<*> -> {
                    val elementType = receiverType.arrayElementTypeOrNull()
                        ?: throw CodeGenerationException("Cannot determine the element type of $receiverType in ${invocation.function.canonicalName}")
                    when (accessor) {
                        ArrayAccessor.GET_FALLIBLE -> InvokeIntrinsic(arrayType.rawGetterWithFallibleBoundsCheck)
                        ArrayAccessor.GET_PANIC -> InvokeIntrinsic(arrayType.rawGetterWithPanicBoundsCheck)
                        ArrayAccessor.SET_FALLIBLE -> InvokeIntrinsic(arrayType.rawSetterWithFallibleBoundsCheck, Pair(2, elementType))
                        ArrayAccessor.SET_PANIC -> InvokeIntrinsic(arrayType.rawSetterWithPanicBoundsCheck, Pair(2, elementType))
                    }
                }
                else -> {
                    check(arrayType == EmergeArrayBaseType)
                    when (accessor) {
                        ArrayAccessor.GET_FALLIBLE -> InvokeVirtual(
                            EmergeArrayType.VIRTUAL_FUNCTION_HASH_GET_ELEMENT_FALLIBLE,
                            context.registerIntrinsic(arrayAbstractFallibleGet).type,
                        )
                        ArrayAccessor.GET_PANIC -> InvokeVirtual(
                            EmergeArrayType.VIRTUAL_FUNCTION_HASH_GET_ELEMENT_PANIC,
                            context.registerIntrinsic(arrayAbstractPanicGet).type,
                        )
                        ArrayAccessor.SET_FALLIBLE -> InvokeVirtual(
                            EmergeArrayType.VIRTUAL_FUNCTION_HASH_SET_ELEMENT_FALLIBLE,
                            context.registerIntrinsic(arrayAbstractFallibleSet).type,
                        )
                        ArrayAccessor.SET_PANIC -> InvokeVirtual(
                            EmergeArrayType.VIRTUAL_FUNCTION_HASH_SET_ELEMENT_PANIC,
                            context.registerIntrinsic(arrayAbstractPanicSet).type,
                        )
                    }
                }
            }
        }

        private fun findForStaticFunction(invocation: IrStaticDispatchFunctionInvocationExpression, context: EmergeLlvmContext): ArrayDispatchOverride {
            if (invocation.function.isArrayNew) {
                val arrayType = context.getArrayObjectType(invocation.evaluatesTo)
                val elementType = invocation.evaluatesTo.arrayElementTypeOrNull()
                    ?: throw CodeGenerationException("Cannot determine the element type of ${invocation.evaluatesTo} in ${invocation.function.canonicalName}")
                if (arrayType !is EmergeArrayType<*>) {
                    return InvokeDynamicNew(elementType)
                }
                return InvokeIntrinsic(
                    arrayType.defaultValueConstructor,
                    Pair(1, elementType),
                    createdElementType = elementType,
                )
            }

            if (invocation.function.isArrayEmpty) {
                val arrayType = context.getArrayObjectType(invocation.evaluatesTo)
                val elementType = invocation.evaluatesTo.arrayElementTypeOrNull()
                    ?: throw CodeGenerationException("Cannot determine the element type of ${invocation.evaluatesTo} in ${invocation.function.canonicalName}")
                if (arrayType !is EmergeArrayType<*>) {
                    return InvokeDynamicEmpty(elementType)
                }
                return InvokeIntrinsic(
                    arrayType.emptyValueConstructor,
                    createdElementType = elementType,
                )
            }

            if (invocation.function.canonicalName.simpleName == "copy" && invocation.function.parameters.size == 5) {
                val sourceArrayType = context.getArrayObjectType(invocation.arguments[0].type)
                if (sourceArrayType !== context.getArrayObjectType(invocation.arguments[2].type)) {
                    return None
                }
                return when (sourceArrayType) {
                    EmergeS8ArrayType -> InvokeIntrinsic(EmergeS8ArrayCopyFn)
                    EmergeU8ArrayType -> InvokeIntrinsic(EmergeU8ArrayCopyFn)
                    EmergeS16ArrayType -> InvokeIntrinsic(EmergeS16ArrayCopyFn)
                    EmergeU16ArrayType -> InvokeIntrinsic(EmergeU16ArrayCopyFn)
                    EmergeS32ArrayType -> InvokeIntrinsic(EmergeS32ArrayCopyFn)
                    EmergeU32ArrayType -> InvokeIntrinsic(EmergeU32ArrayCopyFn)
                    EmergeS64ArrayType -> InvokeIntrinsic(EmergeS64ArrayCopyFn)
                    EmergeU64ArrayType -> InvokeIntrinsic(EmergeU64ArrayCopyFn)
                    EmergeSWordArrayType -> InvokeIntrinsic(EmergeSWordArrayCopyFn)
                    EmergeUWordArrayType -> InvokeIntrinsic(EmergeUWordArrayCopyFn)
                    EmergeBooleanArrayType -> InvokeIntrinsic(EmergeBoolArrayCopyFn)
                    else -> None
                }
            }

            return None
        }
    }
}

/**
 * @return for a `emerge.core.Array<E>` (also when referenced through a type parameter bound by one): `E`
 */
private fun IrType.arrayElementTypeOrNull(): IrType? = when (this) {
    is IrParameterizedType -> arguments.values.singleOrNull()?.type
    is IrGenericTypeReference -> effectiveBound.arrayElementTypeOrNull()
    else -> null
}

private enum class ArrayAccessor {
    GET_FALLIBLE,
    GET_PANIC,
    SET_FALLIBLE,
    SET_PANIC,
    ;
}

/**
 * @return the value of [expression] if it is a literal that needs no code to be evaluated, `null` otherwise.
 */
internal fun EmergeLlvmContext.literalConstant(expression: IrExpression): LlvmConstant<*>? = when (expression) {
    is IrIntegerLiteralExpression -> when ((expression.evaluatesTo as IrSimpleType).baseType.canonicalName) {
        EmergeConstants.CoreModule.S8_TYPE_NAME -> s8(expression.value.byteValueExact())
        EmergeConstants.CoreModule.U8_TYPE_NAME -> u8(expression.value.shortValueExact().toUByte())
        EmergeConstants.CoreModule.S16_TYPE_NAME -> s16(expression.value.shortValueExact())
        EmergeConstants.CoreModule.U16_TYPE_NAME -> u16(expression.value.intValueExact().toUShort())
        EmergeConstants.CoreModule.S32_TYPE_NAME -> s32(expression.value.intValueExact())
        EmergeConstants.CoreModule.U32_TYPE_NAME -> u32(expression.value.longValueExact().toUInt())
        EmergeConstants.CoreModule.S64_TYPE_NAME -> s64(expression.value.longValueExact())
        EmergeConstants.CoreModule.U64_TYPE_NAME -> u64(expression.value.toLong().toULong())
        EmergeConstants.CoreModule.SWORD_TYPE_NAME -> sWord(expression.value.longValueExact())
        EmergeConstants.CoreModule.UWORD_TYPE_NAME -> uWord(expression.value.toLong().toULong())
        else -> throw CodeGenerationException("Unsupported integer literal type ${expression.evaluatesTo}")
    }
    is IrBooleanLiteralExpression -> i1(expression.value)
    is IrNullLiteralExpression -> nullValue(getReferenceSiteType(expression.evaluatesTo))
    else -> null
}
