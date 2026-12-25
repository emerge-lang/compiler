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

import compiler.ast.expression.IdentifierExpression
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.binding.BoundVariable
import compiler.binding.SemanticallyAnalyzable
import compiler.binding.basetype.BoundBaseType
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.context.effect.PartialObjectInitialization
import compiler.binding.context.effect.VariableInitialization
import compiler.binding.context.effect.VariableLifetime
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.impurity.ReadingVariableBeyondBoundary
import compiler.binding.impurity.VariableUsedAsMutable
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.ErroneousType
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.SourceHint
import compiler.diagnostic.notAllMemberVariablesInitialized
import compiler.diagnostic.notAllMixinsInitialized
import compiler.diagnostic.typeNotAValue
import compiler.diagnostic.undefinedIdentifier
import compiler.diagnostic.useOfUninitializedVariable
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrAtomInstanceExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableAccessExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration

class BoundIdentifierExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: IdentifierExpression
) : BoundExpression<IdentifierExpression> {
    val identifier: String = declaration.identifier.value

    override val type: BoundTypeReference?
        get() = when(val localReferral = referral) {
            is ReferringVariable -> localReferral.variable.getTypeInContext(context)
            is ReferringType -> localReferral.typeOfValue
            null -> null
        }

    override val implications: List<BoundExpression.ResultImplication> get() = VariableTypeRefinement.nonNullImplications(this)

    /** @see VariableTypeRefinement.pathOf */
    val refinablePath: VariableTypeRefinement.Path? get() {
        val variable = (referral as? ReferringVariable)?.variable ?: return null
        if (!VariableTypeRefinement.canBeRefined(variable)) {
            return null
        }

        return VariableTypeRefinement.Path(variable, emptyList())
    }

    var referral: Referral? = null
        private set

    private val _modifiedContext = MutableExecutionScopedCTContext.deriveFrom(context)
    override val modifiedContext: ExecutionScopedCTContext = _modifiedContext

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        // attempt variable
        val variable = context.resolveVariable(identifier)

        if (variable != null) {
            referral = ReferringVariable(variable)
        } else {
            val type: BoundTypeReference? = context.resolveType(
                NamedTypeReference(declaration.identifier)
            ).takeUnless { it is ErroneousType }

            if (type == null) {
                diagnosis.undefinedIdentifier(declaration.identifier)
            } else {
                referral = ReferringType(type)
            }
        }

        referral?.semanticAnalysisPhase1(diagnosis)
    }

    override fun markEvaluationResultUsed() {
        referral?.markEvaluationResultUsed()
    }

    override fun setEvaluationResultUsage(valueUsage: ValueUsage) {
        referral?.setUsageContext(valueUsage)
    }

    fun allowPartiallyUninitializedValue() {
        (referral as? ReferringVariable)?.allowPartiallyUninitializedValue()
    }

    override val borrowsFrom: Set<BoundVariable> get() = (referral as? ReferringVariable)?.variable?.valueBorrowsFrom ?: emptySet()

    override val notIsolatedBecause: List<SourceHint> get() {
        // a var could hold the value of any of its assignments, so only a value that is initialized once is explained
        val variable = (referral as? ReferringVariable)?.variable
            ?.takeIf { it.kind == BoundVariable.Kind.LOCAL_VARIABLE && !it.isReAssignable }
            ?: return emptyList()
        val initializedFrom = variable.initializerExpression?.notIsolatedBecause?.takeUnless { it.isEmpty() } ?: return emptyList()
        return listOf(SourceHint(
            variable.declaration.declaredAt,
            "${variable.name} holds that value",
        )) + initializedFrom
    }

    private var typeReferralAllowed = false

    /** to be called on receivers of invocations, which may refer to a type to invoke one of its static functions */
    fun allowTypeReferral() {
        typeReferralAllowed = true
    }

    override val isEvaluationResultAnchored get() = referral?.isEvaluationResultAnchored ?: false
    override val isCompileTimeConstant get() = referral?.isCompileTimeConstant ?: false

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        val localReferral = referral
        if (localReferral is ReferringType && localReferral.atom == null && !typeReferralAllowed) {
            diagnosis.typeNotAValue(declaration.identifier)
        }
        referral?.semanticAnalysisPhase2(diagnosis)
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        referral?.semanticAnalysisPhase3(diagnosis)
    }

    override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        referral?.visitReadsBeyond(boundary, visitor)
    }

    override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
        referral?.visitWritesBeyond(boundary, visitor)
    }

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        // nothing to do. identifiers must always be unambiguous so there is no use for this information
    }

    override fun setNothrow(boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
        // nothing to do
    }

    sealed interface Referral : SemanticallyAnalyzable {
        val span: Span

        override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = Unit
        override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = Unit
        override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = Unit

        /** @see BoundExpression.findReadsBeyond */
        fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor)

        /** @see BoundExpression.findWritesBeyond */
        fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor)

        /** @see BoundExpression.markEvaluationResultUsed */
        fun markEvaluationResultUsed()

        /** @see BoundExpression.setEvaluationResultUsage */
        fun setUsageContext(valueUsage: ValueUsage)

        /** @see BoundExpression.isCompileTimeConstant */
        val isCompileTimeConstant: Boolean

        /** @see BoundExpression.isEvaluationResultAnchored */
        val isEvaluationResultAnchored: Boolean
    }
    inner class ReferringVariable(val variable: BoundVariable) : Referral {
        override val span = declaration.span
        private var usageContext = VariableUsageContext.WRITE
        private var allowPartiallyUninitialized: Boolean = false
        /* variables are always anchored, refcount on assignment + deferred refcount of the value at scope exit */
        override val isEvaluationResultAnchored get() = true

        fun allowPartiallyUninitializedValue() {
            allowPartiallyUninitialized = true
        }

        override fun markEvaluationResultUsed() {
            usageContext = VariableUsageContext.READ
        }

        override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
            variable.semanticAnalysisPhase1(diagnosis)
        }

        override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
            variable.semanticAnalysisPhase2(diagnosis)
        }

        private var usage: ValueUsage? = null
        override fun setUsageContext(valueUsage: ValueUsage) {
            this.usage = valueUsage
            if (valueUsage.freezes && variable.typeAtDeclarationTime?.mutability == TypeMutability.OWN && VariableTypeRefinement.canBeRefined(variable)) {
                // the code after this sees the value as const; see VariableLifetime for the usages within the same expression
                _modifiedContext.trackSideEffect(VariableTypeRefinement.Effect.Freeze(variable))
            }
        }

        override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
            val initializationState = variable.getInitializationStateInContext(context)
            if (usageContext.requiresInitialization) {
                if (initializationState != VariableInitialization.State.INITIALIZED) {
                    diagnosis.useOfUninitializedVariable(
                        variable,
                        this@BoundIdentifierExpression,
                        initializationState == VariableInitialization.State.MAYBE_INITIALIZED,
                    )
                }

                if (!allowPartiallyUninitialized) {
                    variable.getTypeInContext(context)
                        ?.let { it as? RootResolvedTypeReference }
                        ?.baseType
                        ?.let { baseType ->
                            val partialState = context.getEphemeralState(PartialObjectInitialization, variable)
                            partialState.getUninitializedMembers(baseType)
                                .takeUnless { it.isEmpty() }
                                ?.let {
                                    diagnosis.notAllMemberVariablesInitialized(it, declaration.span)
                                }

                            partialState.getUninitializedMixins(baseType)
                                .takeUnless { it.isEmpty() }
                                ?.let {
                                    diagnosis.notAllMixinsInitialized(it, declaration.span)
                                }
                        }
                }
            }

            if (usage != null) {
                val lifeStateBeforeUsage = context.getEphemeralState(VariableLifetime, variable)
                val repetitionRelativeToVariable = context.getRepetitionBehaviorRelativeTo(variable.modifiedContext)
                val effect = VariableLifetime.handleUsage(lifeStateBeforeUsage, this, usage!!, repetitionRelativeToVariable, diagnosis)
                effect?.let(_modifiedContext::trackSideEffect)
            }

            if (variable.kind.allowsVisibility) {
                variable.visibility.validateAccessFrom(declaration.span, variable, diagnosis)
            }
        }

        override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
            if (context.containsWithinBoundary(variable, boundary)) {
                return
            }
            if (isCompileTimeConstant) {
                return
            }
            visitor.visit(
                ReadingVariableBeyondBoundary(
                this@BoundIdentifierExpression,
                this,
                usage ?: IrrelevantValueUsage,
            )
            )
        }

        override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
            if (context.containsWithinBoundary(variable, boundary)) {
                return
            }
            if (usage?.usedAsType?.mutability?.isMutable == true) {
                visitor.visit(VariableUsedAsMutable(this, this.usage!!))
            }
        }

        override val isCompileTimeConstant: Boolean
            get() {
                val isInitializedToCompileTimeConstant = variable.initializerExpression?.isCompileTimeConstant == true
                val typeIsImmutable = (variable.typeAtDeclarationTime?.mutability ?: TypeMutability.IMMUTABLE) == TypeMutability.IMMUTABLE
                return !variable.isReAssignable && isInitializedToCompileTimeConstant && typeIsImmutable
            }
    }
    inner class ReferringType(val reference: BoundTypeReference) : Referral {
        override val span = declaration.span

        /** non-null iff [reference] refers to an atom: then the expression evaluates to its instance */
        val atom: BoundBaseType? = (reference as? RootResolvedTypeReference)
            ?.takeIf { it.baseType.isAtom && it.arguments.isNullOrEmpty() }
            ?.baseType

        val typeOfValue: BoundTypeReference = if (atom != null) reference.withMutability(TypeMutability.IMMUTABLE) else reference

        override fun markEvaluationResultUsed() {}

        override fun visitReadsBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
            // reading type information outside the boundary is pure because type information is compile-time constant
        }

        override fun visitWritesBeyond(boundary: CTContext, visitor: ImpurityVisitor) {
            // reading type information outside the boundary is pure because type information is compile-time constant
        }

        override fun setUsageContext(valueUsage: ValueUsage) {
            // not needed, because type information is compile-time constant
        }

        override val isCompileTimeConstant = true
        override val isEvaluationResultAnchored = true // typeinfos are static, no refcounting needed
    }

    override val isEvaluationResultReferenceCounted = false

    private val _backendIr by lazy {
        (referral as? ReferringVariable)?.let { referral ->
            IrVariableAccessExpressionImpl(
                referral.variable.backendIrDeclaration,
                type!!.toBackendIr(),
            )
        } ?: (referral as? ReferringType)?.atom?.let { atom ->
            IrAtomInstanceExpressionImpl(atom.toBackendIr() as IrClass, type!!.toBackendIr())
        } ?: error("direct type references shouldn't pass semantic analysis; ${declaration.span}")
    }

    override fun toBackendIrExpression(): IrExpression = _backendIr

    private enum class VariableUsageContext(
        val requiresInitialization: Boolean,
    ) {
        READ(true),
        WRITE(false),
    }
}

internal class IrVariableAccessExpressionImpl(
    override val variable: IrVariableDeclaration,
    override val evaluatesTo: IrType = variable.type,
) : IrVariableAccessExpression

internal class IrAtomInstanceExpressionImpl(
    override val atom: IrClass,
    override val evaluatesTo: IrType,
) : IrAtomInstanceExpression
