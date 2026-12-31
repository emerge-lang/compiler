package io.github.tmarsteel.emerge.backend.llvm.dsl

import com.sun.jna.NativeLong
import com.sun.jna.ptr.NativeLongByReference
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmMetadataRef
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmModuleFlagBehavior
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmUnnamedAddr
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmValueRef
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmVisibility

open class LlvmContext(val target: LlvmTarget) : AutoCloseable {
    val ref = Llvm.LLVMContextCreate()
    /* todo: rename to moduleRef */
    val module = Llvm.LLVMModuleCreateWithNameInContext("app", ref)
    val targetMachine = target.createTargetMachine()
    val targetData = targetMachine.targetData
    init {
        Llvm.LLVMSetTarget(module, target.triple)
        Llvm.LLVMSetModuleDataLayout(module, targetData.ref)
    }
    val rawPointer = Llvm.LLVMPointerTypeInContext(ref, 0)
    val globalsScope = NameScope("global")

    fun <T : LlvmType> nullValue(type: T): LlvmConstant<T> = LlvmConstant(
        Llvm.LLVMConstNull(type.getRawInContext(this)),
        type,
    )

    fun <T : LlvmType> undefValue(type: T): LlvmConstant<T> = LlvmConstant(
        Llvm.LLVMGetUndef(type.getRawInContext(this)),
        type,
    )

    fun <T : LlvmType> poisonValue(type: T): LlvmConstant<T> = LlvmConstant(
        Llvm.LLVMGetPoison(type.getRawInContext(this)),
        type,
    )

    fun <T : LlvmType> addGlobal(
        initialValue: LlvmConstant<T>,
        mode: LlvmThreadLocalMode,
        name: String? = null,
        /**
         * With any other than [LlvmLinkage.PRIVATE] and [LlvmLinkage.INTERNAL], other object files can refer to the
         * global by its [name], see [declareGlobal]
         */
        linkage: LlvmLinkage = LlvmLinkage.PRIVATE,
    ): LlvmGlobal<T> {
        val rawRef = Llvm.LLVMAddGlobal(
            module,
            initialValue.type.getRawInContext(this),
            name ?: globalsScope.next(),
        )
        val allocation = LlvmGlobal(rawRef, initialValue.type)
        Llvm.LLVMSetThreadLocalMode(rawRef, mode)
        Llvm.LLVMSetInitializer(rawRef, initialValue.raw)
        Llvm.LLVMSetLinkage(rawRef, linkage)
        if (linkage == LlvmLinkage.PRIVATE || linkage == LlvmLinkage.INTERNAL) {
            Llvm.LLVMSetUnnamedAddress(rawRef, LlvmUnnamedAddr.GLOBAL_UNNAMED_ADDR)
        } else {
            Llvm.LLVMSetVisibility(rawRef, LlvmVisibility.HIDDEN)
            assureHasSymbolName(rawRef, name ?: throw CodeGenerationException("Globals with linkage $linkage need a name"))
        }
        return allocation
    }

    /**
     * Declares a global that is defined in another object file, with linkage [LlvmLinkage.EXTERNAL].
     */
    fun <T : LlvmType> declareGlobal(
        type: T,
        mode: LlvmThreadLocalMode,
        name: String,
        visibility: LlvmVisibility = LlvmVisibility.HIDDEN,
    ): LlvmGlobal<T> {
        val rawRef = Llvm.LLVMAddGlobal(module, type.getRawInContext(this), name)
        Llvm.LLVMSetLinkage(rawRef, LlvmLinkage.EXTERNAL)
        Llvm.LLVMSetVisibility(rawRef, visibility)
        Llvm.LLVMSetThreadLocalMode(rawRef, mode)
        assureHasSymbolName(rawRef, name)
        return LlvmGlobal(rawRef, type)
    }

    /**
     * Declares a function that is defined in another object file.
     */
    fun <R : LlvmType> declareFunction(name: String, type: LlvmFunctionType<R>): LlvmFunction<R> {
        val rawRef = Llvm.LLVMAddFunction(module, name, type.getRawInContext(this))
        Llvm.LLVMSetVisibility(rawRef, LlvmVisibility.HIDDEN)
        assureHasSymbolName(rawRef, name)
        return LlvmFunction(LlvmConstant(rawRef, LlvmFunctionAddressType), type)
    }

    /**
     * If there already is a symbol of the desired name, LLVM silently picks another one. Other object files wouldn't
     * find the symbol then, or a wrong one.
     */
    fun assureHasSymbolName(global: LlvmValueRef, name: String) {
        val lengthRef = NativeLongByReference()
        val actualName = Llvm.LLVMGetValueName2(global, lengthRef).getByteArray(0, lengthRef.value.toInt()).toString(Charsets.UTF_8)
        if (actualName != name) {
            throw CodeGenerationException("There are multiple definitions of the symbol $name")
        }
    }

    /**
     * To be called once the module is complete. Without these, LLVM drops the debug information.
     */
    fun addDebugInfoModuleFlags() {
        addModuleFlag(
            LlvmModuleFlagBehavior.ERROR,
            "Debug Info Version",
            this.s32(Llvm.LLVMDebugMetadataVersion()).toMetadata(),
        )
        // the platform module for Linux reads the line tables at runtime to print source locations in stack traces
        // (emerge-platform-linux/sourcelocations.em). It reads exactly this version.
        addModuleFlag(
            LlvmModuleFlagBehavior.ERROR,
            "Dwarf Version",
            this.s32(4).toMetadata(),
        )
    }

    fun addModuleFlag(behavior: LlvmModuleFlagBehavior, id: String, value: LlvmMetadataRef) {
        val idBytes = id.toByteArray(Charsets.UTF_8)
        Llvm.LLVMAddModuleFlag(module, behavior, idBytes, NativeLong(idBytes.size.toLong()), value)
    }

    fun getNamedFunctionAddress(name: String): LlvmConstant<LlvmFunctionAddressType>? {
        val raw = Llvm.LLVMGetNamedFunction(module, name) ?: return null
        return LlvmConstant(raw, LlvmFunctionAddressType)
    }

    override fun close() {
        Llvm.LLVMDisposeModule(module)
        Llvm.LLVMContextDispose(ref)
    }
}