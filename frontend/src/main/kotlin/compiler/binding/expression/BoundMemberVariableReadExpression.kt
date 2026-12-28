/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.binding.expression

import compiler.ast.AstFunctionAttribute
import compiler.ast.VariableOwnership
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.MemberAccessExpression
import compiler.ast.type.SlotOwnership
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.AccessorKind
import compiler.binding.BoundFunction
import compiler.binding.IrCodeChunkImpl
import compiler.binding.BoundVariable
import compiler.binding.SeanHelper
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.effect.PartialObjectInitialization
import compiler.binding.context.effect.VariableInitialization
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.expression.BoundExpression.Companion.tryAsVariable
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.misc_ir.IrCreateStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrDropStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrIsNullExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.misc_ir.convertOwnedValue
import compiler.binding.type.BoundTypeArgument
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.*
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import io.github.tmarsteel.emerge.backend.api.ir.*

class BoundMemberVariableReadExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: MemberAccessExpression,
    val valueExpression: BoundExpression<*>,
    val isNullSafeAccess: Boolean,
    val memberName: String
) : BoundExpression<MemberAccessExpression> {
    private val seanHelper = SeanHelper()
    private var physicalMembers: Set<BoundBaseTypeMemberVariable> = emptySet()
    private val physicalMember: BoundBaseTypeMemberVariable? get() = physicalMembers.firstOrNull()
    private val getterInvocation: BoundInvocationExpression = InvocationExpression(
        declaration,
        null,
        emptyList(),
        declaration.span,
    ).bindTo(context, GetterFilter(), boundReceiver = valueExpression, operandUsagesAppliedByCaller = true)

    /**
     * The type of this expression. Is null before semantic analysis phase 2 is finished; remains null afterward if the
     * type could not be determined
     */
    override val type: BoundTypeReference? get() {
        val valueType = valueExpression.type ?: return null

        val unrefinedType = typeIfObjectNotNull
            ?.withCombinedNullability(if (valueType.isNullable && isNullSafeAccess) TypeReference.Nullability.NULLABLE else TypeReference.Nullability.UNSPECIFIED)
            ?: return null

        val path = refinablePath ?: return unrefinedType
        return VariableTypeRefinement.refinedType(path, unrefinedType, context)
    }

    /** like [type], given that the object is not null, and without considering refinements */
    private val typeIfObjectNotNull: BoundTypeReference? get() {
        val valueType = valueExpression.type ?: return null

        return if (physicalMember == null) {
            getterInvocation.type
        } else {
            val rawMemberType = physicalMember!!.type ?: return null
            val instantiatedType = rawMemberType.instantiateAllParameters(valueType.inherentTypeBindings)

            when {
                // a decorated value is of the mutability of the object; a const one is const anyway
                physicalMember!!.isDecorated && instantiatedType.mutability != TypeMutability.IMMUTABLE -> instantiatedType.withMutability(valueExpression.type?.mutability?.limitedTo(TypeMutability.MUTABLE))
                physicalMember!!.isDecorated -> instantiatedType
                // a referred object keeps its mutability, whoever reads it; so does one of a type parameter bound to a ref one
                physicalMember!!.ownership == SlotOwnership.REF -> instantiatedType
                instantiatedType is BoundTypeArgument && instantiatedType.isReferredInSlot -> instantiatedType.type
                // an owned one has no more mutability than the holder it is read through
                else -> instantiatedType.limitedThrough(BoundTypeReference.mutabilityCarrier(context, valueType))
            }
        }
    }

    /**
     * @see VariableTypeRefinement.pathOf
     */
    val refinablePath: VariableTypeRefinement.Path? get() {
        if (isNullSafeAccess || getterInvocation.functionToInvoke != null) {
            return null
        }

        val member = physicalMembers.singleOrNull() ?: return null
        if (!VariableTypeRefinement.memberValueIsStable(member, valueExpression.type)) {
            return null
        }

        val holderPath = VariableTypeRefinement.pathOf(valueExpression) ?: return null
        return holderPath + member
    }

    /** whether a getter creates the value anew for every read. Available after [semanticAnalysisPhase2] */
    val isFreshObject: Boolean get() = physicalMember == null && getterInvocation.returnsFreshObject

    override val implications: List<BoundExpression.ResultImplication> get() = VariableTypeRefinement.nonNullImplications(this)

    /** whether the member is of a type parameter that is bound to a `ref` type argument, see [compiler.ast.type.SlotOwnership] */
    private val isReadFromReferringSlot: Boolean get() {
        val valueType = valueExpression.type ?: return false
        return physicalMember?.type?.instantiateAllParameters(valueType.inherentTypeBindings)?.isReferredInSlot == true
    }

    override val borrowsFrom: Set<BoundVariable> get() {
        if (physicalMember == null) {
            return getterInvocation.borrowsFrom
        }
        val holderBorrowsFrom = valueExpression.borrowsFrom
        // a referred object isn't part of the holder's object graph
        if (holderBorrowsFrom.isEmpty() || type?.canChangeThrough != true || physicalMember!!.ownership == SlotOwnership.REF || isReadFromReferringSlot) {
            return emptySet()
        }
        return holderBorrowsFrom
    }

    override val modifiedContext = getterInvocation.modifiedContext

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        seanHelper.phase1(diagnosis) {
            valueExpression.semanticAnalysisPhase1(diagnosis)
            valueExpression.markEvaluationResultUsed()
            getterInvocation.semanticAnalysisPhase1(diagnosis)
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        seanHelper.phase2(diagnosis) { phaseCtx ->
            valueExpression.semanticAnalysisPhase2(diagnosis)

            val valueType = valueExpression.type
            if (valueType == null) {
                phaseCtx.markErroneous()
                return@phase2
            }

            if (valueType.isNullable && !isNullSafeAccess) {
                diagnosis.unsafeObjectTraversal(valueExpression, declaration.accessOperatorToken)
            }
            else if (!valueType.isNullable && isNullSafeAccess) {
                diagnosis.superfluousSafeObjectTraversal(valueExpression, declaration.accessOperatorToken)
            }

            val availableGetters = mutableSetOf<BoundFunction>()
            physicalMembers = valueType.findMemberVariable(memberName)
            physicalMembers.forEach { it.semanticAnalysisPhase2(diagnosis) }
            if (physicalMembers.isNotEmpty()) {
                // partially uninitialized is okay as this class verifies that itself
                (valueExpression as? BoundIdentifierExpression)?.allowPartiallyUninitializedValue()
            }
            var isGetterMissingAttribute = false
            diagnosis.doWithTransformedFindings(getterInvocation::semanticAnalysisPhase2) { findings ->
                findings.mapNotNull { finding ->
                    if (finding is SuperfluousSafeObjectTraversal) {
                        // already reported by this class
                        return@mapNotNull null
                    }

                    if (finding is AmbiguousInvocationDiagnostic && finding.invocation === getterInvocation.declaration) {
                        availableGetters.addAll(finding.candidates)
                        return@mapNotNull null
                    }

                    if (finding is UnresolvableFunctionOverloadDiagnostic && finding.functionNameReference.span == declaration.memberName.span) {
                        availableGetters.clear()
                        return@mapNotNull null
                    }

                    if (finding is FunctionMissingAttributeDiagnostic && finding.span == declaration.span) {
                        isGetterMissingAttribute = true
                    }

                    return@mapNotNull if (physicalMembers.isEmpty()) {
                        finding
                    } else {
                        null
                    }
                }
            }
            getterInvocation.functionToInvoke?.let(availableGetters::add)
            if (physicalMembers.isEmpty()) {
                getterInvocation.receiverUsage?.let(valueExpression::setEvaluationResultUsage)
            }

            if (availableGetters.isEmpty() && physicalMember != null) {
                val isInitialized = valueExpression.tryAsVariable()?.let {
                    context.getEphemeralState(PartialObjectInitialization, it).getMemberInitializationState(physicalMember!!) == VariableInitialization.State.INITIALIZED
                } ?: true

                if (!isInitialized) {
                    diagnosis.useOfUninitializedMember(physicalMember!!, declaration)
                }
            }

            if (availableGetters.size + physicalMembers.size > 1) {
                diagnosis.ambiguousMemberVariableRead(this, physicalMembers, availableGetters)
            }

            // there is a function by that name, and that it isn't a getter has been reported
            if (availableGetters.size + physicalMembers.size == 0 && !isGetterMissingAttribute) {
                diagnosis.unresolvableMemberVariable(declaration, valueExpression.type)
            }
        }
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        valueExpression.setNothrow(boundary)
        getterInvocation.setNothrow(boundary)
    }

    private var usageContextSet = false
    private var resultUsage: ValueUsage? = null
    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        check(!usageContextSet)
        usageContextSet = true
        resultUsage = valueUsage

        if (physicalMember == null) {
            // the receiver is used as the argument to the getter, see semanticAnalysisPhase2
            getterInvocation.setEvaluationResultUsage(valueUsage)
            return
        }

        if (physicalMember != null && type?.canChangeThrough != true) {
            // using the derived value doesn't have an impact on the holder object because the invariants are guaranteed
            // by the member variable type alone, and don't depend on the type of the reference to the holder object
            valueExpression.setEvaluationResultUsage(TransientValueUsage(valueExpression.declaration.span))
            return
        }

        val valueUsedAsType = valueExpression.type
            ?.withMutability(valueUsage.usedAsType?.mutability ?: TypeMutability.READONLY)
        // captured = false here because: the host object isn't being referenced; and the result value is already captured
        // by nature of being stored in an object member, so need to further validate that
        valueExpression.setEvaluationResultUsage(ValueUsage.deriveFromAndThen(
            deriveUsingType = valueUsedAsType,
            deriveWithOwnership = VariableOwnership.BORROWED,
            andThen = valueUsage,
        ))
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        seanHelper.phase3(diagnosis, runIfErrorsPreviously = false) {
            // the getter invocation checks this by itself
            resultUsage?.takeIf { physicalMember != null }?.let { usage ->
                val borrowedFrom = borrowsFrom
                if (escapesOwnObjectGraph(borrowedFrom, usage)) {
                    diagnosis.add(OwnDerivedValueCapturedDiagnostic(describeOwnObjectGraph(borrowedFrom), declaration.span))
                }
            }
            if (physicalMember != null) {
                valueExpression.semanticAnalysisPhase3(diagnosis)
                physicalMember!!.validateAccessFrom(declaration.memberName.span, diagnosis)
            } else {
                getterInvocation.semanticAnalysisPhase3(diagnosis)
            }
        }
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        seanHelper.requirePhase2Done()
        if (seanHelper.phase2HadErrors) {
            return
        }

        if (physicalMember == null) {
            getterInvocation.visitReadsBeyond(boundary, visitor)
        } else {
            valueExpression.visitReadsBeyond(boundary, visitor)
        }
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        seanHelper.requirePhase2Done()
        if (seanHelper.phase2HadErrors) {
            return
        }

        if (physicalMember == null) {
            getterInvocation.visitWritesBeyond(boundary, visitor)
        } else {
            valueExpression.visitWritesBeyond(boundary, visitor)
        }
    }

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        // nothing to do, the type of any object member is predetermined;
        // the evaluation result type also must not influence accessor selection
    }

    /** whether the object is not needed after the member was read, so it has to be released. Then, only the reference to the member keeps that alive */
    private val releasesObjectAfterRead: Boolean get() = valueExpression.isEvaluationResultReferenceCounted

    /** the member is converted to a nullable type then, so it has to be owned; see [convertOwnedValue] */
    private val isResultConvertedToNullable: Boolean get() = isNullSafeAccess && valueExpression.type?.isNullable == true

    override val isEvaluationResultReferenceCounted get() = if (physicalMember != null) {
        releasesObjectAfterRead || isResultConvertedToNullable
    } else {
        getterInvocation.isEvaluationResultReferenceCounted
    }
    override val isEvaluationResultAnchored get() = if (physicalMember != null) {
        !isEvaluationResultReferenceCounted && !physicalMember!!.isReAssignable && valueExpression.isEvaluationResultAnchored
    } else {
        getterInvocation.isEvaluationResultAnchored
    }
    override val isCompileTimeConstant get() = valueExpression.isCompileTimeConstant

    override fun toBackendIrExpression(): IrExpression {
        if (physicalMember == null) {
            return getterInvocation.toBackendIrExpression()
        }

        val code = ArrayList<IrExecutable>(3)
        val baseTemporary = IrCreateTemporaryValueImpl(valueExpression.toBackendIrExpression())
        code.add(baseTemporary)

        val memberTemporary = IrCreateTemporaryValueImpl(IrClassFieldAccessExpressionImpl(
            IrTemporaryValueReferenceImpl(baseTemporary),
            physicalMember!!.field.toBackendIr(),
            (if (isResultConvertedToNullable) typeIfObjectNotNull else type)!!.toBackendIr(),
        ))
        val memberRefIncrement = IrCreateStrongReferenceStatementImpl(memberTemporary).takeIf { isEvaluationResultReferenceCounted }

        val finalTemporary: IrCreateTemporaryValue = if (!isResultConvertedToNullable) {
            code.add(memberTemporary)
            memberRefIncrement?.let(code::add)
            memberTemporary
        } else {
            val isBaseNullTemporary = IrCreateTemporaryValueImpl(IrIsNullExpressionImpl(IrTemporaryValueReferenceImpl(baseTemporary), context.swCtx))
            code.add(isBaseNullTemporary)
            val nullableResultType = memberTemporary.type.asNullable()
            val nullableMemberTemporary = convertOwnedValue(memberTemporary, nullableResultType)
            val nullLiteral = IrCreateTemporaryValueImpl(IrNullLiteralExpressionImpl(nullableResultType))
            IrCreateTemporaryValueImpl(IrIfExpressionImpl(
                IrTemporaryValueReferenceImpl(isBaseNullTemporary),
                IrImplicitEvaluationExpressionImpl(
                    IrCodeChunkImpl(listOf(nullLiteral)),
                    IrTemporaryValueReferenceImpl(nullLiteral),
                ),
                IrImplicitEvaluationExpressionImpl(
                    IrCodeChunkImpl(listOfNotNull(memberTemporary, memberRefIncrement, nullableMemberTemporary)),
                    IrTemporaryValueReferenceImpl(nullableMemberTemporary),
                ),
                nullableResultType,
            ))
        }
        if (finalTemporary !== memberTemporary) {
            code.add(finalTemporary)
        }
        if (releasesObjectAfterRead) {
            code.add(IrDropStrongReferenceStatementImpl(baseTemporary))
        }

        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(code),
            IrTemporaryValueReferenceImpl(finalTemporary),
        )
    }

    private inner class GetterFilter : BoundInvocationExpression.CandidateFilter {
        override fun inspect(candidate: BoundFunction): BoundInvocationExpression.CandidateFilter.Result {
            return if (candidate.attributes.firstAccessorAttribute?.kind == AccessorKind.Read) {
                BoundInvocationExpression.CandidateFilter.Result.Applicable
            } else {
                BoundInvocationExpression.CandidateFilter.Result.Inapplicable(FunctionMissingAttributeDiagnostic(
                    candidate,
                    this@BoundMemberVariableReadExpression.declaration.span,
                    AstFunctionAttribute.Accessor(AccessorKind.Read, KeywordToken(Keyword.GET)),
                    reason = null,
                ))
            }
        }
    }
}

internal class IrClassFieldAccessExpressionImpl(
    override val base: IrTemporaryValueReference,
    override val field: IrClass.Field,
    override val evaluatesTo: IrType,
) : IrClassFieldAccessExpression