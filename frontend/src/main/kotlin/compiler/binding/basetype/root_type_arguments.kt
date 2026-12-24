package compiler.binding.basetype

import compiler.binding.BoundMemberFunction
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.TypeUnification
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrDynamicDispatchFunctionInvocationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrType

/**
 * Computes [IrDynamicDispatchFunctionInvocationExpression.typeArgumentsByRootFunction] for an invocation of this function.
 *
 * An override either has as many type parameters as the function it overrides, corresponding by position, or none.
 * In the latter case only the receiver can tell the arguments for the parameters it doesn't have: the types of the
 * other parameters are the same on both functions, so they cannot mention them.
 *
 * @param receiverType the type of the receiver in the invocation
 * @param typeArgumentsAtCallSite see [IrDynamicDispatchFunctionInvocationExpression.typeArgumentsAtCallSite]
 */
internal fun BoundMemberFunction.computeTypeArgumentsByRootFunction(
    receiverType: BoundTypeReference,
    typeArgumentsAtCallSite: Map<String, IrType>,
    invokedAt: Span,
): Map<IrMemberFunction, Map<String, IrType>> = roots.associate { root ->
    val typeArguments = if (root.declaredTypeParameters.size == declaredTypeParameters.size) {
        root.declaredTypeParameters.zip(declaredTypeParameters)
            .mapNotNull { (rootParameter, ownParameter) ->
                typeArgumentsAtCallSite[ownParameter.name]?.let { rootParameter.name to it }
            }
            .toMap()
    } else {
        val unification = root.receiverType!!
            .withTypeVariables(root.allTypeParameters)
            .unify(receiverType, invokedAt, TypeUnification.forInferenceOf(
                root.allTypeParameters,
                capturableParameters = root.allTypeParameters - root.declaredTypeParameters.toSet(),
            ))
        root.declaredTypeParameters.associate { it.name to unification.getFinalValueFor(it).toBackendIr() }
    }
    root.toBackendIr() to typeArguments
}
