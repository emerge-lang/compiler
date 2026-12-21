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

import compiler.ast.Expression
import compiler.binding.BoundStatement
import compiler.binding.BoundVariable
import compiler.binding.IrCodeChunkImpl
import compiler.binding.context.effect.VariableTypeRefinement
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrDropStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrExpressionSideEffectsStatementImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.SourceHint
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateStrongReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression

interface BoundExpression<out AstNode : Expression> : BoundStatement<AstNode> {
    /**
     * The type of this expression when evaluated. If the type could not be determined due to semantic errors,
     * this might be a guess or null.
     */
    val type: BoundTypeReference?

    /**
     * To be called before [BoundExecutable.semanticAnalysisPhase2]. Information from the desired type
     * is used to disambiguate and simplify semantic analysis in this expression. Example use cases:
     * * numeric literals can dynamically take on multiple types; this alleviates the user of specifying the type of the
     *   literal explicitly in most cases
     * * lambda functions need to know the type of their parameters to be validated. That information comes from the
     *   called function declaration, through this method.
     */
    fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis)

    /**
     * To be called before [BoundExecutable.semanticAnalysisPhase2], on the collection of an `in` check
     * (`needle in collection`) whose needle has type [elementType]. If the type of the elements of this expression
     * depends on the context, as it does for a range of literals, it should adopt [elementType]. E.g. in
     * `x in -5..=5` with `x: S8`, the range becomes an `S8Range`.
     */
    fun setExpectedElementType(elementType: BoundTypeReference, diagnosis: Diagnosis) = Unit

    /**
     * Must be called after [BoundExecutable.semanticAnalysisPhase1] and before [BoundExecutable.semanticAnalysisPhase2]
     * by the enclosing code running this expression. If this method is called, [setEvaluationResultUsage] must be called
     * later.
     *
     * The intended purposes are:
     * * in the frontend
     *   * detect whether a [BoundIdentifierExpression] is used in read context ([markEvaluationResultUsed] was called)
     *     or in write context ([markEvaluationResultUsed] was not called). Ultimately drives whether initialization of a
     *     referred variable is required.
     * * in the backend:
     *   * detect whether a function invocation returning `Unit` can be left to be optimized to `void` or
     *     whether an artificial reference to `Unit` needs to be generated.
     */
    fun markEvaluationResultUsed() {}

    /**
     * Must be called after [semanticAnalysisPhase2] and before [semanticAnalysisPhase3]. If this method is called,
     * [markEvaluationResultUsed] must have been called earlier.
     *
     * This information is used to enforce purity. This method **MUST NOT** trigger [compiler.diagnostic.ValueNotAssignableDiagnostic]s
     * resulting from a mismatch between this expressions [type] and [ValueUsage.usedAsType]; this is the job of the enclosing
     * code!
     *
     * @param valueUsage If the result of this expression is captured, this is not null and describes how the value
     *                      is captured.
     */
    fun setEvaluationResultUsage(valueUsage: ValueUsage)

    /**
     * The `own` variables that the result of this expression is part of the object graph of (see
     * [compiler.binding.type.BoundTypeReference.requiresIsolatedInflow]), e.g. `{c}` for `c.box` with `c: own Container`. Such a
     * value is borrowed from that graph: it must not be captured, or it could be changed from outside the graph after
     * the graph is frozen. Empty for values that cannot be changed through, or that are not part of such a graph.
     * Available after [semanticAnalysisPhase2].
     */
    val ownDerivation: Set<BoundVariable> get() = emptySet()

    /**
     * Why the value of this expression is not isolated (see [compiler.binding.expression.isIsolatedValue]), beyond
     * what its type says: where it was built from something that is not isolated, and what that was, nearest cause
     * first. Empty where the type of the value explains it on its own. Available after [semanticAnalysisPhase2].
     */
    val notIsolatedBecause: List<SourceHint> get() = emptyList()

    /**
     * implications depending on the behavior of this expression. Available after [semanticAnalysisPhase2]
     */
    val implications: List<ResultImplication> get()= emptyList()

    /**
     * If `true`, the reference counter in the result of this expression already includes a +1 to account for
     * the fact that the expression result might be used. If `false`, code using the expression result must
     * make sure to also emit a [IrCreateStrongReferenceStatement] for the result if needed.
     *
     * Prime use case: function calls, as return values always are counted as per the refcounting rules.
     *
     * **need not be meaningful before [semanticAnalysisPhase3] has completed**
     */
    val isEvaluationResultReferenceCounted: Boolean

    /**
     * A value is anchored with respect to reference counting iff the stack-oriented RAII rules make sure that
     * the reference count of this value is always at least 1. This applies to (non-exhaustively!)
     * * all function parameters, especially borrowed ones (here, the caller does the anchoring)
     * * local variables that are not re-assignable
     * * global variables that are not re-assignable
     *
     * This enables some reference-counting to be elided.
     *
     * **need not be meaningful before [semanticAnalysisPhase3] has completed**
     */
    val isEvaluationResultAnchored: Boolean

    /**
     * Whether the result of this expression could be determined at compile time. This does not imply that anything
     * will be computed at compile time; this barely states whether the result value is runtime-dependent or not.
     *
     * **Need not be meaningful until [semanticAnalysisPhase3] starts.**
     */
    val isCompileTimeConstant: Boolean

    override fun toBackendIrStatement(): IrExecutable {
        return this.wrapIrAsStatement()
    }

    fun toBackendIrExpression(): IrExpression

    companion object {
        /**
         * Iff this expression refers to a variable, returns that variable. Null otherwise.
         */
        fun BoundExpression<*>.tryAsVariable(): BoundVariable? {
            return (this as? BoundIdentifierExpression)
                ?.referral?.let { it as? BoundIdentifierExpression.ReferringVariable }
                ?.variable
        }

        fun BoundExpression<*>.wrapIrAsStatement(): IrExecutable {
            val asIrExpression = this.toBackendIrExpression()

            if (isEvaluationResultReferenceCounted) {
                // the value is ignored, so the reference count needs to be maintained
                val resultTemporary = IrCreateTemporaryValueImpl(asIrExpression)
                return IrCodeChunkImpl(listOf(
                    resultTemporary,
                    IrDropStrongReferenceStatementImpl(IrTemporaryValueReferenceImpl(resultTemporary)),
                ))
            }

            return if (asIrExpression is IrImplicitEvaluationExpressionImpl) {
                asIrExpression.code
            } else {
                IrExpressionSideEffectsStatementImpl(asIrExpression)
            }
        }
    }

    enum class ImplyingResult(val description: String) {
        BOOL_TRUE("evaluates to true"),
        BOOL_FALSE("evaluates to false"),
        NULL_VALUE("evaluates to null"),
        NON_NULL_VALUE("evaluates to a non-null value"),
        ;

        override fun toString(): String = description
    }

    class ResultImplication(
        val onResult: ImplyingResult,
        /** for each variable or member variable reached from it: the type to intersect its type with */
        val typeRefinements: Map<VariableTypeRefinement.Path, BoundTypeReference>,
    ) {
        override fun toString(): String {
            val implies = if (typeRefinements.isEmpty()) "nothing" else {
                typeRefinements.entries.joinToString(
                    separator = " and ",
                    transform = { "${it.key}: ${it.value}" }
                )
            }
            return "$onResult implies that $implies"
        }
    }
}