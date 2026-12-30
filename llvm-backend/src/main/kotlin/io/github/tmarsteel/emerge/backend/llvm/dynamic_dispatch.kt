package io.github.tmarsteel.emerge.backend.llvm

import io.github.tmarsteel.emerge.backend.GET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.SET_AT_INDEX_FN_NAME
import io.github.tmarsteel.emerge.backend.api.ir.IrFullyInheritedMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.buildVTable
import io.github.tmarsteel.emerge.common.EmergeConstants
import java.nio.ByteBuffer
import java.security.MessageDigest

internal var IrMemberFunction.llvmFunctionType: LlvmFunctionType<*> by tackLateInitState()

internal var IrMemberFunction.rootSignatureHash: ULong by tackLateInitState()

/**
 * Sets [rootSignatureHash] for all non-inherited virtual functions on interfaces, and the virtual functions on `emerge.core.Array`.
 *
 * The hash of a function depends on nothing but its own signature: modules get compiled separately, so the code that
 * calls a function through a vtable and the code that builds the vtable have to come to the same hash independently.
 *
 * After this method has run, all the [IrMemberFunction] from that [IrSoftwareContext] will have [signatureHashes]
 * available.
 */
internal fun IrSoftwareContext.assignVirtualFunctionHashes() {
    this.modules
        .asSequence()
        .flatMap { it.packages }
        .flatMap { it.interfaces }
        .flatMap { it.memberFunctions }
        .flatMap { it.overloads }
        .filter { it.overrides.isEmpty() }
        .forEach { memberFn ->
            memberFn.rootSignatureHash = computeRootSignatureHash(memberFn)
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

/**
 * Derived from the mangled name, which is unique among all functions of a program. All bits of the result have to be
 * evenly distributed, because [buildVTable] looks for a few adjacent ones that are distinct among all the functions
 * in a vtable.
 */
private fun computeRootSignatureHash(memberFn: IrMemberFunction): ULong {
    val digest = MessageDigest.getInstance("SHA-256").digest(Mangler.computeMangledNameFor(memberFn).toByteArray(Charsets.UTF_8))
    return ByteBuffer.wrap(digest).getLong().toULong()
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
