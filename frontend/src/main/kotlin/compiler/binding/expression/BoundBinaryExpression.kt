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
import compiler.ast.expression.BinaryExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.ErroneousType
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnosis.Companion.doWithTransformedFindings
import compiler.diagnostic.FunctionMissingAttributeDiagnostic
import compiler.diagnostic.OperatorNotDeclaredDiagnostic
import compiler.diagnostic.UnresolvableFunctionOverloadDiagnostic
import compiler.lexer.Keyword

class BoundBinaryExpression(
    override val context: ExecutionScopedCTContext,
    override val declaration: BinaryExpression,
    val hiddenInvocation: BoundInvocationExpression,
) : BoundExpression<Expression> by hiddenInvocation {
    override fun setExpectedEvaluationResultType(type: BoundTypeReference, diagnosis: Diagnosis) {
        if (type is RootResolvedTypeReference && type.baseType.isCoreScalar) {
            hiddenInvocation.receiverExpression!!.setExpectedEvaluationResultType(type, diagnosis)
            hiddenInvocation.valueArguments[0].setExpectedEvaluationResultType(type, diagnosis)
        }

        hiddenInvocation.setExpectedEvaluationResultType(type, diagnosis)
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        if (declaration.operator.operatorElement == Keyword.IN) {
            // `needle in collection` is `collection.contains(needle)`. The type of the needle tells a range of
            // literals which type its elements have: `x in -5..=5` with `x: S8` is an S8Range.
            // The type of the needle is only known here if it doesn't take phase 2 to determine it, as for a
            // variable; for e.g. `x + 1 in -5..=5`, the range keeps its default type.
            val needle = hiddenInvocation.valueArguments.single()
            val needleType = if (needle is BoundNumericLiteral) null else needle.type?.takeUnless { it is ErroneousType }
            needleType?.let { hiddenInvocation.receiverExpression!!.setExpectedElementType(it, diagnosis) }
        }

        diagnosis.doWithTransformedFindings(hiddenInvocation::semanticAnalysisPhase2) { diags ->
            diags.map { hiddenReporting ->
                if (hiddenReporting !is UnresolvableFunctionOverloadDiagnostic || hiddenReporting.functionNameReference != hiddenInvocation.functionNameToken) {
                    return@map hiddenReporting
                }

                OperatorNotDeclaredDiagnostic(
                    "Binary operator ${declaration.operator.name} (function ${hiddenInvocation.functionNameToken.value}) not declared for type ${hiddenReporting.receiverType ?: "<unknown>"}",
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