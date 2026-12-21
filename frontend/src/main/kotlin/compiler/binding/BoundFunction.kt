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

package compiler.binding

import compiler.ast.FunctionDeclaration
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundDeclaredBaseTypeMemberFunction
import compiler.binding.basetype.InheritedBoundMemberFunction
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.effect.CallFrameExit
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

interface BoundFunction : SemanticallyAnalyzable, DefinitionWithVisibility, AnnotationSubject {
    override val annotationTarget: CanonicalElementName.BaseType? get() = EmergeConstants.CoreModule.Annotations.FUNCTION_TARGET

    /**
     * The context to which the function is bound; e.g. the source-file context for top-level functions
     * and the interface/class context for member functions.
     */
    val parentContext: CTContext

    val annotations: BoundAnnotationSet

    /**
     * The root context of the function; these constraints hold:
     * * [parentContext] is a parent of [functionRootContext]
     * * [ExecutionScopedCTContext.isFunctionRoot] is `true`
     * * [ExecutionScopedCTContext.isScopeBoundary] is `true`
     * * [CTContext.resolveTypeParameter] can resolve all type parameters of the function
     *   (explicit ones declared on the function and ones inherited from the parent context, e.g. class type parameters)
     */
    val functionRootContext: ExecutionScopedCTContext

    val declaredAt: Span

    /**
     * The type of the receiver. Is null if the declared function has no receiver or if the declared receiver type
     * could not be resolved. See [declaresReceiver] to resolve the ambiguity.
     *
     * Available after [semanticAnalysisPhase1].
     */
    val receiverType: BoundTypeReference?

    /**
     * Whether this function declares a receiver. This allows disambiguating the case of a function without receiver
     * and a function with receiver whichs receiver type couldn't be resolved
     */
    val declaresReceiver: Boolean

    val name: String
    val attributes: BoundFunctionAttributeList

    /**
     * For `external(C)` functions, the name of the C symbol the function binds to; see
     * [io.github.tmarsteel.emerge.backend.api.ir.IrFunction.externalSymbolName]. `null` otherwise.
     */
    val externalSymbolName: String?
        get() {
            val externalAttribute = attributes.externalAttribute ?: return null
            if (externalAttribute.ffiName.value != "C") {
                return null
            }
            return externalAttribute.symbolName?.content?.content ?: name
        }

    override val visibility get()= attributes.visibility

    /**
     * All type parameters that are in play for this function signature, including ones inherited from context (e.g.
     * class member functions inherit type parameters from the class they are defined in).
     */
    val allTypeParameters: List<BoundTypeParameter>

    /**
     * The type parameters actually declared on this very function signature. In contrast to [allTypeParameters],
     * invocations can only specifiy [declaredTypeParameters] explicitly.
     */
    val declaredTypeParameters: List<BoundTypeParameter>

    /**
     * The side effect category of this function, strictly as derived from [attributes].
     */

    /**
     * How invoking this function affects the call frame of the caller. Is derived solely from [attributes] and [returnType].
     */
    val callFrameExitEffectOnInvocation: CallFrameExit.FunctionBehavior get() {
        val mustThrowOrTerminate = returnType != null && returnType!!.isNonNullableNothing
        val terminates = mustThrowOrTerminate && attributes.isDeclaredNothrow

        return CallFrameExit.FunctionBehavior(
            throws = when {
                attributes.isDeclaredNothrow -> CallFrameExit.Occurrence.NEVER
                mustThrowOrTerminate -> CallFrameExit.Occurrence.GUARANTEED
                else -> CallFrameExit.Occurrence.POSSIBLY
            },
            terminates = when {
                terminates -> CallFrameExit.Occurrence.GUARANTEED
                else -> CallFrameExit.Occurrence.POSSIBLY
            }
        )
    }

    val programTerminationBehavior: CallFrameExit.Occurrence
        get() = if (attributes.isDeclaredNothrow && returnType != null && returnType!!.isNonNullableNothing) {
            CallFrameExit.Occurrence.GUARANTEED
        } else {
            CallFrameExit.Occurrence.POSSIBLY
        }

    val parameters: BoundParameterList

    val parameterTypes: List<BoundTypeReference?>
        get() = parameters.parameters.map { it.typeAtDeclarationTime }

    val returnType: BoundTypeReference?

    val canonicalName: CanonicalElementName.Function

    override fun toStringForErrorMessage() = "function $name"

    fun toBackendIr(): IrFunction
}

interface BoundMemberFunction : BoundFunction {
    val declaration: FunctionDeclaration

    /**
     * the [BoundBaseType] that declared this function. If `interface A` declares function `foo`
     * and interface `B` extends `A` without overriding `foo`, [declaredOnType] for `B::foo` will be `A`.
     */
    val declaredOnType: BoundBaseType

    /**
     * the [BoundBaseType] that owns this function. If `interface A` declares function `foo`
     * and interface `B` extends `A` without overriding `foo`, [ownerBaseType] for `B::foo` will be `B`.
     */
    val ownerBaseType: BoundBaseType

    /**
     * Whether this member function supports dynamic dispatch and whether it can be inherited from subtypes.
     * `null` if that cannot be determined (e.g. type error in the declared receiver).
     * Available after [semanticAnalysisPhase1].
     */
    val isVirtual: Boolean?

    val isAbstract: Boolean

    /**
     * Becomes meaningful during [semanticAnalysisPhase3].
     */
    val overrides: Set<InheritedBoundMemberFunction>?

    /**
     * A root is the function found by repeatedly following [overrides] until you hit a function that doesn't override
     * anything (= is original).
     *
     * **becomes available at the same time as [overrides].**
     */
    val roots: Set<BoundDeclaredBaseTypeMemberFunction>

    override fun toBackendIr(): IrMemberFunction
}