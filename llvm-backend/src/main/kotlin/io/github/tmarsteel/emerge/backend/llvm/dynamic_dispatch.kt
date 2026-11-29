package io.github.tmarsteel.emerge.backend.llvm

import io.github.tmarsteel.emerge.backend.GET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.SET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrFullyInheritedMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrGenericTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrInterface
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArrayType
import io.github.tmarsteel.emerge.common.EmergeConstants

internal var IrMemberFunction.llvmFunctionType: LlvmFunctionType<*> by tackLateInitState()

internal var IrMemberFunction.rootSignatureHash: ULong by tackLateInitState()

/**
 * Sets [rootSignatureHash] for all non-inherited virtual functions on interfaces, and the virtual functions on `emerge.core.Array`.
 * This needs the entire application context so clashes between interfaces used on the same class can be avoided reliably.
 *
 * After this method has run, all the [IrMemberFunction] from that [IrSoftwareContext] will have [signatureHashes]
 * available.
 */
internal fun IrSoftwareContext.assignVirtualFunctionHashes() {
    val interfacePooler = Pooler<IrInterface>()
    this.modules
        .asSequence()
        .flatMap { it.packages }
        .flatMap { it.classes }
        .map { it.allDistinctSupertypesExceptAny }
        .forEach(interfacePooler::mustBeInSamePool)

    this.modules
        .asSequence()
        .flatMap { it.packages }
        .flatMap { it.interfaces }
        .forEach(interfacePooler::assureInSomePool)

    interfacePooler.pools.forEach { interfacePool ->
        interfacePool
            .flatMap { it.memberFunctions }
            .flatMap { it.overloads }
            .filter { it.overrides.isEmpty() }
            .forEachIndexed { index, memberFn ->
                var hash = memberFn.canonicalName.simpleName.hashCode().toULong()
                for (param in memberFn.parameters) {
                    hash = 31u * hash + param.type.toStringForSignature().hashCode().toULong()
                }

                memberFn.rootSignatureHash = (hash shl 32) or (index.toULong())
            }
    }

    // array special case
    this.modules
        .flatMap { it.packages }
        .single { it.name == EmergeConstants.CoreModule.NAME }
        .classes
        .single { it.canonicalName.simpleName == "Array" }
        .memberFunctions
        .flatMap { it.overloads }
        .forEach { arrayMemberFn ->
            if (arrayMemberFn.canonicalName.simpleName == GET_AT_INDEX_FN_NAME && arrayMemberFn.parameters.size == 2) {
                arrayMemberFn.rootSignatureHash = EmergeArrayType.VIRTUAL_FUNCTION_HASH_GET_ELEMENT_FALLIBLE
            }
            if (arrayMemberFn.canonicalName.simpleName == SET_AT_INDEX_FN_NAME && arrayMemberFn.parameters.size == 3) {
                arrayMemberFn.rootSignatureHash = EmergeArrayType.VIRTUAL_FUNCTION_HASH_SET_ELEMENT_FALLIBLE
            }
            if (arrayMemberFn.canonicalName.simpleName == "getOrPanic" && arrayMemberFn.parameters.size == 2) {
                arrayMemberFn.rootSignatureHash = EmergeArrayType.VIRTUAL_FUNCTION_HASH_GET_ELEMENT_PANIC
            }
            if (arrayMemberFn.canonicalName.simpleName == "setOrPanic" && arrayMemberFn.parameters.size == 3) {
                arrayMemberFn.rootSignatureHash = EmergeArrayType.VIRTUAL_FUNCTION_HASH_SET_ELEMENT_PANIC
            }
        }
}


internal val IrMemberFunction.signatureHashes: Set<ULong> by tackLazyVal {
    when {
        this is IrFullyInheritedMemberFunction -> superFunction.signatureHashes
        overrides.isEmpty() -> setOf(rootSignatureHash)
        else -> overrides.flatMap { it.signatureHashes }.toSet()
    }
}

/**
 * For each of [signatureHashes], the function that defines it. A vtable slot has the LLVM signature of that function.
 */
internal val IrMemberFunction.rootFunctionsBySignatureHash: Map<ULong, IrMemberFunction> by tackLazyVal {
    when {
        this is IrFullyInheritedMemberFunction -> superFunction.rootFunctionsBySignatureHash
        overrides.isEmpty() -> mapOf(rootSignatureHash to this)
        else -> overrides.flatMap { it.rootFunctionsBySignatureHash.entries }.associate { it.key to it.value }
    }
}

private fun IrBaseType.toStringForSignature(): String = canonicalName.toString().lengthEncode()
/**
 * @param insideBound whether this is (part of) the bound of a type parameter; references to type parameters in there
 * stand for the base types of their bounds, as the bound may mention the parameter itself (`T : Comparable<T>`).
 */
private fun IrType.toStringForSignature(insideBound: Boolean = false): String = when(this) {
    is IrGenericTypeReference -> if (insideBound) effectiveBound.baseTypesForSignature() else effectiveBound.toStringForSignature(insideBound = true)
    is IrParameterizedType -> simpleType.toStringForSignature() + arguments.entries
        .sortedBy { (name, _) -> simpleType.baseType.parameters.indexOfFirst { it.name == name } }
        .joinToString(
            prefix = "<",
            transform = { (_, arg) -> arg.variance.name.lowercase() + "$" + arg.type.toStringForSignature(insideBound) },
            separator = ",",
            postfix = ">"
        )
    is IrSimpleType -> baseType.toStringForSignature()
    is IrIntersectionType -> components.joinToString(
        transform = { it.toStringForSignature(insideBound) },
        separator = "&",
    )
    is IrUnionType -> components.joinToString(
        transform = { it.toStringForSignature(insideBound) },
        separator = "|",
    )
}

private fun IrType.baseTypesForSignature(): String = when(this) {
    is IrGenericTypeReference -> parameter.name.lengthEncode()
    is IrParameterizedType -> simpleType.toStringForSignature()
    is IrSimpleType -> baseType.toStringForSignature()
    is IrIntersectionType -> components.joinToString(
        transform = { it.baseTypesForSignature() },
        separator = "&",
    )
    is IrUnionType -> components.joinToString(
        transform = { it.baseTypesForSignature() },
        separator = "|",
    )
}

private fun String.lengthEncode(): String = length.toString(36).lowercase() + "$" + this