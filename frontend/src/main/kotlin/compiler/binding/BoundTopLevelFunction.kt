package compiler.binding

import compiler.ast.FunctionDeclaration
import compiler.ast.type.SlotOwnership
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeVariance
import compiler.binding.context.CTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.IllegalMainSignatureDiagnostic
import compiler.diagnostic.illegalFunctionBody
import compiler.diagnostic.missingFunctionBody
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class BoundTopLevelFunction(
    parentContext: CTContext,
    annotations: BoundAnnotationSet,
    functionRootContext: MutableExecutionScopedCTContext,
    declaration: FunctionDeclaration,
    attributes: BoundFunctionAttributeList,
    declaredTypeParameters: List<BoundTypeParameter>,
    parameters: BoundParameterList,
    body: Body?,
) : BoundDeclaredFunction(
    parentContext,
    annotations,
    functionRootContext,
    declaration,
    attributes,
    declaredTypeParameters,
    parameters,
    body,
) {
    override val canonicalName by lazy {
        CanonicalElementName.Function(
            parentContext.packageName,
            name,
        )
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        super.semanticAnalysisPhase3(diagnosis)
        validateMainSignature(diagnosis)
        if (attributes.impliesNoBody) {
            if (body != null) {
                diagnosis.illegalFunctionBody(declaration)
            }
        } else if (body == null) {
            diagnosis.missingFunctionBody(declaration)
        }
    }

    /**
     * The entry point can ask for the root token and the process arguments, each at most once and in any order.
     * It is not generic, and returns nothing: there is nobody to receive a value once the program ends.
     */
    private fun validateMainSignature(diagnosis: Diagnosis) {
        if (name != MAIN_FUNCTION_NAME) {
            return
        }

        if (declaredTypeParameters.isNotEmpty()) {
            diagnosis.add(IllegalMainSignatureDiagnostic(declaredAt, "is not generic: the platform module cannot provide type arguments"))
        } else {
            var seenWorld = false
            var seenArgv = false
            var illegalParameterSpan: Span? = null
            for (parameter in parameters.parameters) {
                val type = parameter.typeAtDeclarationTime ?: return
                when {
                    isWorldParameter(type) -> {
                        if (seenWorld) {
                            illegalParameterSpan = parameter.declaration.span
                            break
                        }
                        seenWorld = true
                    }
                    isArgvParameter(type) -> {
                        if (seenArgv) {
                            illegalParameterSpan = parameter.declaration.span
                            break
                        }
                        seenArgv = true
                    }
                    else -> {
                        illegalParameterSpan = parameter.declaration.span
                        break
                    }
                }
            }
            if (illegalParameterSpan != null) {
                diagnosis.add(IllegalMainSignatureDiagnostic(illegalParameterSpan))
            }
        }

        val localReturnType = returnType
        if (localReturnType != null && !localReturnType.isErroneous && !(localReturnType is RootResolvedTypeReference && localReturnType.baseType == functionRootContext.swCtx.unit)) {
            diagnosis.add(IllegalMainSignatureDiagnostic(declaredAt, "returns nothing: `fn main() { ... }`, or a single expression that has no value"))
        }
    }

    private fun isWorldParameter(type: BoundTypeReference): Boolean {
        val world = type as? RootResolvedTypeReference ?: return false
        return !world.isNullable
            && world.baseType.canonicalName == EmergeConstants.PlatformModule.WORLD_TYPE_NAME
            && (world.mutability == TypeMutability.READONLY || world.mutability == TypeMutability.MUTABLE)
            && world.arguments.isNullOrEmpty()
    }

    private fun isArgvParameter(type: BoundTypeReference): Boolean {
        val array = type as? RootResolvedTypeReference ?: return false
        if (array.isNullable
            || array.baseType.canonicalName != EmergeConstants.CoreModule.ARRAY_TYPE_NAME
            || array.mutability != TypeMutability.IMMUTABLE
        ) {
            return false
        }

        val elementArgument = array.arguments?.singleOrNull() ?: return false
        if (elementArgument.variance != TypeVariance.UNSPECIFIED || elementArgument.ownership != SlotOwnership.OWNED) {
            return false
        }

        val element = elementArgument.type as? RootResolvedTypeReference ?: return false
        return !element.isNullable
            && element.baseType.canonicalName == EmergeConstants.CoreModule.OS_STRING_TYPE_NAME
            && element.mutability == TypeMutability.IMMUTABLE
            && element.arguments.isNullOrEmpty()
    }

    companion object {
        const val MAIN_FUNCTION_NAME = "main"
    }

    private val backendIr by lazy { IrTopLevelFunctionImpl(this) }
    override fun toBackendIr(): IrFunction = backendIr
}

private class IrTopLevelFunctionImpl(
    private val boundFn: BoundTopLevelFunction,
) : IrFunction {
    override val canonicalName = boundFn.canonicalName
    override val parameters = boundFn.parameters.parameters.map { it.backendIrDeclaration }
    override val typeParameters by lazy { boundFn.declaredTypeParameters.map { it.toBackendIr() } }
    override val declaresReceiver = boundFn.declaresReceiver
    override val returnType by lazy { boundFn.returnType!!.toBackendIr() }
    override val implementation = boundFn.backendImplementation
    override val externalSymbolName = boundFn.externalSymbolName
    override val isNothrow = boundFn.attributes.isDeclaredNothrow
    override val body: IrCodeChunk? by lazy { boundFn.getFullBodyBackendIr() }
    override val declaredAt = boundFn.declaredAt
}
