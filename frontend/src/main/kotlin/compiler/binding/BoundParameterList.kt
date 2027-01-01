package compiler.binding

import compiler.ast.ParameterList
import compiler.ast.VariableOwnership
import compiler.binding.context.ExecutionScopedCTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.parameterDeclaredMoreThanOnce

class BoundParameterList(
    val context: ExecutionScopedCTContext,
    val declaration: ParameterList,
    val parameters: List<BoundParameter>
) {
    val declaredReceiver: BoundParameter? = parameters.firstOrNull()?.takeIf { it.name == RECEIVER_PARAMETER_NAME }
    init {
        declaredReceiver?.defaultOwnership = VariableOwnership.BORROWED
    }
    
    val modifiedContext: ExecutionScopedCTContext = parameters.lastOrNull()?.modifiedContext ?: context

    fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        parameters.forEachIndexed { index, parameter ->
            // double names
            if (index > 0) {
                val previousWithSameName = parameters.subList(0, index).find { it !== parameter && it.name == parameter.name }
                if (previousWithSameName != null) {
                    diagnosis.parameterDeclaredMoreThanOnce(previousWithSameName.declaration, parameter.declaration)
                }
            }

            parameter.semanticAnalysisPhase1(diagnosis)
        }
    }

    fun map(newOriginContext: ExecutionScopedCTContext, mapper: (parameter: BoundParameter, isReceiver: Boolean, contextCarry: ExecutionScopedCTContext) -> BoundParameter): BoundParameterList {
        val newParameters = ArrayList<BoundParameter>(parameters.size)
        for (parameter in parameters) {
            val newParameter = mapper(parameter, parameter === declaredReceiver, newOriginContext)
            newParameters.add(newParameter)
        }

        return BoundParameterList(
            newOriginContext,
            ParameterList(newParameters.map { it.declaration }),
            newParameters,
        )
    }

    companion object {
        const val RECEIVER_PARAMETER_NAME = "self"
    }
}

typealias BoundParameter = BoundVariable