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
import compiler.ast.expression.UnaryExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.diagnostic.FunctionMissingAttributeDiagnostic.Companion.requireOperatorAttribute
import compiler.diagnostic.OperatorNotDeclaredDiagnostic
import compiler.diagnostic.PrefixOperatorNeedsParenthesesDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic

class BoundUnaryExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: UnaryExpression,
    private val hiddenInvocation: BoundInvocationExpression,
) : BoundExpression<Expression> by hiddenInvocation {
    val operand: BoundExpression<*> get() = hiddenInvocation.receiverExpression!!

    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        if (type is RootResolvedTypeReference && type.baseType.isCoreScalar) {
            hiddenInvocation.receiverExpression!!.setExpectedEvaluationResultType(type, diagnosis)
        }

        hiddenInvocation.setExpectedEvaluationResultType(type, diagnosis)
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        hiddenInvocation.semanticAnalysisPhase1(diagnosis)
        declaration.weakerThanEnclosingOperator?.let { enclosing ->
            diagnosis.add(PrefixOperatorNeedsParenthesesDiagnostic(declaration, enclosing))
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        diagnosis.doWithTransformedFindings(hiddenInvocation::semanticAnalysisPhase2) { findings ->
            findings.map { hiddenReporting ->
                if (hiddenReporting !is UnresolvableFunctionOverloadDiagnostic || hiddenReporting.functionNameReference != hiddenInvocation.functionNameToken) {
                    return@map hiddenReporting
                }

                OperatorNotDeclaredDiagnostic(
                    "Unary operator ${declaration.operator.name} (function ${hiddenInvocation.functionNameToken.value}) not declared for type ${hiddenReporting.receiverType ?: "<unknown>"}",
                    declaration,
                )
            }
        }

        requireOperatorAttribute(
            hiddenInvocation,
            this,
            diagnosis,
        )
    }
}

