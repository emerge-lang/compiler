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

package compiler.ast

import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.TypeParameter
import compiler.ast.type.TypeReference
import compiler.binding.BoundDeclaredFunction
import compiler.binding.BoundFunctionAttributeList
import compiler.binding.BoundParameterList
import compiler.binding.BoundTopLevelFunction
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundDeclaredBaseTypeMemberFunction
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.ReceiverlessMemberFunctionContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.type.BoundTypeParameter.Companion.chain
import compiler.binding.type.RootResolvedTypeReference
import compiler.lexer.IdentifierToken
import compiler.lexer.KeywordToken
import compiler.lexer.OperatorToken

data class FunctionDeclaration(
    val annotations: AstAnnotationSet,
    val declarationKeyword: KeywordToken,
    val attributes: List<AstFunctionAttribute>,
    val name: IdentifierToken,
    val typeParameters: List<TypeParameter>,
    val parameters: ParameterList,
    val parsedReturnType: TypeReference?,
    val body: Body?,
) : AstFileLevelDeclaration {
    override val declaredAt = name.span

    fun bindToAsTopLevel(context: CTContext): BoundTopLevelFunction {
        lateinit var boundFn: BoundTopLevelFunction
        val boundAnnotations = annotations.bindTo(context, { boundFn })
        val (boundTypeParams, contextWithTypeParams) = typeParameters.chain(context)
        val functionRootContext = MutableExecutionScopedCTContext.functionRootIn(contextWithTypeParams)
        val attributes = BoundFunctionAttributeList(functionRootContext, { boundFn }, attributes)
        val boundParameterList = parameters.bindTo(functionRootContext)
        val boundBody = body?.bindTo(MutableExecutionScopedCTContext.deriveNewScopeFrom(boundParameterList.modifiedContext))

        boundFn = BoundTopLevelFunction(
            context,
            boundAnnotations,
            functionRootContext,
            this,
            attributes,
            boundTypeParams,
            boundParameterList,
            boundBody,
        )
        return boundFn
    }

    fun bindToAsMember(
        entryDeclaration: BaseTypeMemberFunctionDeclaration,
        context: CTContext,
        receiverType: AstAbsoluteTypeReference,
        getTypeDef: () -> BoundBaseType
    ): BoundDeclaredBaseTypeMemberFunction {
        lateinit var boundFn: BoundDeclaredBaseTypeMemberFunction
        val declaresReceiver = parameters.parameters.firstOrNull()?.name?.value == BoundParameterList.RECEIVER_PARAMETER_NAME
        val contextOfSignature = if (declaresReceiver) context else ReceiverlessMemberFunctionContext(context)
        val (boundTypeParams, contextWithTypeParams) = typeParameters.chain(contextOfSignature)
        val functionRootContext = MutableExecutionScopedCTContext.functionRootIn(contextWithTypeParams)
        val attributes = BoundFunctionAttributeList(functionRootContext, { boundFn }, attributes)
        val lazyReceiverType = { context.resolveType(receiverType) as RootResolvedTypeReference }
        val boundParameterList = parameters.bindTo(functionRootContext, lazyReceiverType)
        val boundBody = body?.bindTo(MutableExecutionScopedCTContext.deriveNewScopeFrom(boundParameterList.modifiedContext))

        boundFn = BoundDeclaredBaseTypeMemberFunction(
            context,
            functionRootContext,
            entryDeclaration,
            annotations.bindTo(context, { boundFn }),
            attributes,
            boundTypeParams,
            boundParameterList,
            boundBody,
            getTypeDef,
            lazyReceiverType,
        )
        return boundFn
    }

    sealed interface Body {
        fun bindTo(context: ExecutionScopedCTContext): BoundDeclaredFunction.Body

        class SingleExpression(
            val equalsOperatorToken: OperatorToken,
            val expression: Expression
        ) : Body {
            override fun bindTo(context: ExecutionScopedCTContext): BoundDeclaredFunction.Body {
                return BoundDeclaredFunction.Body.SingleExpression(
                    this,
                    expression.bindTo(context),
                )
            }
        }

        /** There is a body, but the module that the function is in has been compiled already */
        data object CompiledElsewhere : Body {
            override fun bindTo(context: ExecutionScopedCTContext): BoundDeclaredFunction.Body {
                return BoundDeclaredFunction.Body.CompiledElsewhere(AstCodeChunk(emptyList()).bindTo(context))
            }
        }

        class Full(val code: AstCodeChunk) : Body {
            override fun bindTo(context: ExecutionScopedCTContext): BoundDeclaredFunction.Body {
                return BoundDeclaredFunction.Body.Full(code.bindTo(context))
            }
        }
    }
}
