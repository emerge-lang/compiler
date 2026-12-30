package io.github.tmarsteel.emerge.backend.llvm.dsl

import com.sun.jna.ptr.NativeLongByReference
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm

data class LlvmFunction<out R : LlvmType>(
    val address: LlvmConstant<LlvmFunctionAddressType>,
    val type: LlvmFunctionType<R>,
) {
    val name: String get() {
        val lengthRef = NativeLongByReference()
        val nameCharsPtr = Llvm.LLVMGetValueName2(address.raw, lengthRef)
        val nameBytes = nameCharsPtr.getByteArray(0, lengthRef.value.toInt())
        return String(nameBytes)
    }

    /** whether anything in the module refers to this function */
    val isUsed: Boolean get() = Llvm.LLVMGetFirstUse(address.raw) != null

    fun addAttributeToFunction(attribute: LlvmFunctionAttribute) {
        val contextRef = Llvm.LLVMGetTypeContext(Llvm.LLVMTypeOf(address.raw))
        val attrRef = attribute.getRawInContext(contextRef)
        Llvm.LLVMAddAttributeAtIndex(address.raw, -1, attrRef)
    }

    var diFunction: LlvmDebugInfo.Scope.Function? = null
        set(value) {
            Llvm.LLVMSetSubprogram(address.raw, value?.ref)
            field = value
        }
}