package io.github.tmarsteel.emerge.backend.llvm.codegen

import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.llvm.IrSimpleTypeImpl
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.GetElementPointerStep
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmGlobal
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeClassType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocated
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeHeapAllocatedValueBaseType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeS8ArrayType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.buildConstantSliceOf
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.fieldOfMemberVariable
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.staticReifiedType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode

internal fun EmergeLlvmContext.emergeStringLiteral(utf8Bytes: ByteArray): LlvmGlobal<EmergeClassType> {
    val byteArrayConstant = EmergeS8ArrayType.buildConstantIn(
        this,
        utf8Bytes.asList(),
        staticReifiedType(IrSimpleTypeImpl(rawS8Clazz, IrTypeMutability.IMMUTABLE, false)),
        { s8(it) }
    )
    val byteArrayGlobal = addGlobal(byteArrayConstant, LlvmThreadLocalMode.NOT_THREAD_LOCAL)
    // UTF-8 continuation bytes are 10xxxxxx, every other byte starts a codepoint
    val nCodepoints = utf8Bytes.count { (it.toInt() and 0xC0) != 0x80 }
    val stringLiteralConstant = stringType.buildStaticConstant(mapOf(
        stringType.irClass.fieldOfMemberVariable("utf8Data") to buildConstantSliceOf(byteArrayGlobal, utf8Bytes.size.toLong()),
        stringType.irClass.fieldOfMemberVariable("size") to uWord(nCodepoints.toULong()),
    ))
    return addGlobal(stringLiteralConstant, LlvmThreadLocalMode.NOT_THREAD_LOCAL)
}

internal fun EmergeLlvmContext.emergeStringLiteral(value: String): LlvmGlobal<EmergeClassType> {
    return emergeStringLiteral(value.toByteArray(Charsets.UTF_8))
}

context(b: BasicBlockBuilder<*, *>)
internal fun LlvmValue<LlvmPointerType<out EmergeHeapAllocated>>.anyValueBase(): GetElementPointerStep<EmergeHeapAllocatedValueBaseType> {
    return this.type.pointed.pointerToCommonBase(b, this@anyValueBase)
}

context(b: BasicBlockBuilder<*, *>)
internal fun LlvmType.sizeof(): LlvmValue<EmergeUWordType> {
    return LlvmValue(Llvm.LLVMSizeOf(this.getRawInContext(b.context)), EmergeUWordType)
}