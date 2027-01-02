package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import com.google.common.collect.MapMaker
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.IntrinsicsNotImplementedException
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseTypeFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrFullyInheritedMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrGenericTypeReference
import io.github.tmarsteel.emerge.backend.api.ir.IrGlobalVariable
import io.github.tmarsteel.emerge.backend.api.ir.IrInterface
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrIntrinsicType
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.github.tmarsteel.emerge.backend.api.ir.IrSourceFile
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeVariance
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType
import io.github.tmarsteel.emerge.backend.llvm.Autoboxer
import io.github.tmarsteel.emerge.backend.llvm.IrSimpleTypeImpl
import io.github.tmarsteel.emerge.backend.llvm.ModuleOwnership
import io.github.tmarsteel.emerge.backend.llvm.associateByErrorOnDuplicate
import io.github.tmarsteel.emerge.backend.llvm.autoboxer
import io.github.tmarsteel.emerge.backend.llvm.bodyDefined
import io.github.tmarsteel.emerge.backend.llvm.boundBaseTypeOrNull
import io.github.tmarsteel.emerge.backend.llvm.codegen.ExecutableResult
import io.github.tmarsteel.emerge.backend.llvm.codegen.ExpressionResult
import io.github.tmarsteel.emerge.backend.llvm.codegen.emergeStringLiteral
import io.github.tmarsteel.emerge.backend.llvm.codegen.emitCode
import io.github.tmarsteel.emerge.backend.llvm.codegen.emitExpressionCode
import io.github.tmarsteel.emerge.backend.llvm.codegen.emitRead
import io.github.tmarsteel.emerge.backend.llvm.codegen.emitWrite
import io.github.tmarsteel.emerge.backend.llvm.codegen.findSimpleTypeBound
import io.github.tmarsteel.emerge.backend.llvm.codegen.isAlwaysReplacedOnInvocation
import io.github.tmarsteel.emerge.backend.llvm.codegen.literalConstant
import io.github.tmarsteel.emerge.backend.llvm.codegen.sizeof
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder.Companion.retVoid
import io.github.tmarsteel.emerge.backend.llvm.dsl.DiBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction.Companion.callIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmConstant
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmContext
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAddressType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAttribute
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmGlobal
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmTarget
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS8Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.dsl.buildConstantIn
import io.github.tmarsteel.emerge.backend.llvm.dsl.i1
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.dsl.u8
import io.github.tmarsteel.emerge.backend.llvm.hasNothrowAbi
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.abortOnException
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.retFallibleVoid
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.exceptions.unwindContextSize
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.exceptions.unwindCursorSize
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.exceptions.unwindRegisterIp
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.executablePathFromLoader
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.locateExecutableThroughLoader
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.openFlagDirectory
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.openFlagNoFollow
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.statLinkCount
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.statMode
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.statSizeInWords
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.libc.syscallNumberGetdents64
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.addressOfBuiltin
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.intrinsicNumberOperations
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.isNullBuiltin
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.reflectAnyTypeFunction
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.reflectionBaseTypeDynamicInstance
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.reflectionBaseTypeFunction
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.reflectionBaseTypeIsSameObjectAs
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.safemathFns
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.typeOfTypeArgument
import io.github.tmarsteel.emerge.backend.llvm.isNothing
import io.github.tmarsteel.emerge.backend.llvm.isUnit
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmDwarfEmissionKind
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmLinkage
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmUnnamedAddr
import io.github.tmarsteel.emerge.backend.llvm.jna.NativeI32FlagGroup
import io.github.tmarsteel.emerge.backend.llvm.llvmFunctionType
import io.github.tmarsteel.emerge.backend.llvm.llvmName
import io.github.tmarsteel.emerge.backend.llvm.llvmRef
import io.github.tmarsteel.emerge.backend.llvm.llvmType
import io.github.tmarsteel.emerge.backend.llvm.rawLlvmRef
import io.github.tmarsteel.emerge.backend.llvm.receivesReifiedTypeArguments
import io.github.tmarsteel.emerge.backend.llvm.reifiedTypeArgumentValues
import io.github.tmarsteel.emerge.backend.llvm.representativeComponent
import io.github.tmarsteel.emerge.backend.llvm.typeinfoHolder
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import java.util.Collections
import java.util.IdentityHashMap

internal enum class EmergeMainParameterKind {
    WORLD,
    ARGV,
}

internal data class EmergeMainParameter(
    val kind: EmergeMainParameterKind,
    val type: IrType,
)

private fun classifyMainParameter(type: IrType): EmergeMainParameterKind? {
    if (type is IrSimpleType
        && !type.isNullable
        && type.baseType.canonicalName == EmergeConstants.PlatformModule.WORLD_TYPE_NAME
        && (type.mutability == IrTypeMutability.READONLY || type.mutability == IrTypeMutability.MUTABLE)
    ) {
        return EmergeMainParameterKind.WORLD
    }

    if (type !is IrParameterizedType
        || type.isNullable
        || type.simpleType.baseType.canonicalName != EmergeConstants.CoreModule.ARRAY_TYPE_NAME
        || type.mutability != IrTypeMutability.IMMUTABLE
    ) {
        return null
    }
    val elementArgument = type.arguments.values.singleOrNull() ?: return null
    if (elementArgument.variance != IrTypeVariance.INVARIANT) {
        return null
    }
    val element = elementArgument.type as? IrSimpleType ?: return null
    return if (!element.isNullable
        && element.baseType.canonicalName == EmergeConstants.CoreModule.OS_STRING_TYPE_NAME
        && element.mutability == IrTypeMutability.IMMUTABLE
    ) {
        EmergeMainParameterKind.ARGV
    } else {
        null
    }
}

class EmergeLlvmContext(
    target: LlvmTarget,
    val emitDebugInfo: Boolean,
    val ownership: ModuleOwnership = ModuleOwnership.EVERYTHING,
    /**
     * The module whose `main` function starts the program, if the entire program is compiled at once; null if the
     * modules are compiled separately. Then every module brings what is needed to call its own `main`, and which one
     * starts the program is decided when linking.
     */
    val entrypointModule: CanonicalElementName.Package? = null,
) : LlvmContext(target) {
    /**
     * The function that allocates heap memory. Semantically equivalent to libcs
     * `void* malloc(size_t size)`.
     * Must be set by the backend class after [registerIntrinsic]
     */
    lateinit var allocateFunction: LlvmFunction<LlvmPointerType<LlvmVoidType>>

    /**
     * The function the deallocates heap memory. Semantically equivalent to libcs
     * `void free(void* memory)`
     * Must be set by the backend class after [registerIntrinsic]
     */
    lateinit var freeFunction: LlvmFunction<LlvmVoidType>

    /**
     * The function that exits the process. Semantically equivalent to libcs
     * `void exit(int status)`
     * Must be set by the backend class after [registerIntrinsic]
     */
    lateinit var exitFunction: LlvmFunction<LlvmVoidType>

    /**
     * The main function that starts the program, if it is in one of the modules that are being compiled: the one named
     * `main` in [entrypointModule], or, if the modules are compiled separately, the one in the module being compiled.
     * Set by [registerFunction].
     */
    internal lateinit var mainFunction: LlvmFunction<*>

    val hasMainFunction: Boolean get() = this::mainFunction.isInitialized

    /** The module that [mainFunction] is declared in; set along with it */
    internal lateinit var mainFunctionModule: CanonicalElementName.Package
        private set

    /** The requested root-token and argv parameters, in declaration order; set along with [mainFunction]. */
    internal var mainFunctionParameters: List<EmergeMainParameter> = emptyList()
        private set

    /** `emerge.platform.copyArgv`, set by [registerFunction] through the Linux backend. */
    internal lateinit var copyArgvFunction: LlvmFunction<*>

    /** `emerge.platform.World`, set by [registerClass]; the entrypoint constructs the one instance of it */
    internal lateinit var worldType: EmergeClassType

    /**
     * `emerge.platform.printStackTraceToStandardError()`, set by [registerFunction]
     */
    internal lateinit var printStackTraceToStdErrFunction: LlvmFunction<*>

    /**
     * `emerge.std.coresupport.printTo(Throwable, PrintStream) -> Unit`, set by [registerFunction]
     */
    internal lateinit var printThrowableFunction: LlvmFunction<*>

    /** `emerge.core.unwind.fillStackTraceUsing(Throwable, StackTraceCollector)`, set by [registerFunction] */
    internal lateinit var fillStackTraceUsingCollectorFunction: LlvmFunction<*>

    /**
     * the implementation for `emerge.core.unwind.collectStackTrace(U32, Boolean)`.
     * Must be set by the backend class after [registerIntrinsic]
     */
    internal lateinit var collectStackTraceImpl: LlvmFunction<EmergeFallibleCallResult<LlvmPointerType<out EmergeHeapAllocated>>>

    /** `emerge.platform.S8Box` */
    internal lateinit var boxTypeS8: EmergeClassType
    /** `emerge.platform.U8Box` */
    internal lateinit var boxTypeU8: EmergeClassType
    /** `emerge.platform.S16Box` */
    internal lateinit var boxTypeS16: EmergeClassType
    /** `emerge.platform.U16Box` */
    internal lateinit var boxTypeU16: EmergeClassType
    /** `emerge.platform.S32Box` */
    internal lateinit var boxTypeS32: EmergeClassType
    /** `emerge.platform.U32Box` */
    internal lateinit var boxTypeU32: EmergeClassType
    /** `emerge.platform.S64Box` */
    internal lateinit var boxTypeS64: EmergeClassType
    /** `emerge.platform.U64Box` */
    internal lateinit var boxTypeU64: EmergeClassType
    /** `emerge.platform.F32Box` */
    internal lateinit var boxTypeF32: EmergeClassType
    /** `emerge.platform.F64Box` */
    internal lateinit var boxTypeF64: EmergeClassType
    /** `emerge.platform.SWordBox` */
    internal lateinit var boxTypeSWord: EmergeClassType
    /** `emerge.platform.UWordBox` */
    internal lateinit var boxTypeUWord: EmergeClassType
    /** `emerge.platform.BoolBox` */
    internal lateinit var boxTypeBool: EmergeClassType
    /** `emerge.platform.ReflectionBaseTypeBox */
    internal lateinit var boxTypeReflectionBaseType: EmergeClassType
    /** `emerge.platform.ArrayBox` */
    internal lateinit var boxTypeArray: EmergeClassType
    /** `emerge.core.Array` */
    internal lateinit var rawArrayClazz: IrClass
    /** `emerge.core.Weak` */
    internal lateinit var weakType: EmergeClassType
    /** `emerge.ffi.c.CPointer */
    internal lateinit var cPointerType: EmergeClassType
    /** `emerge.ffi.c.COpaquePointer` */
    internal lateinit var cOpaquePointerType: EmergeClassType
    /** `emerge.core.String */
    internal lateinit var stringType: EmergeClassType
    /** `emerge.core.Cell`*/
    internal lateinit var cellType: EmergeClassType
    /** `emerge.core.Lazy` */
    internal lateinit var lazyType: EmergeClassType
    /** `emerge.core.LazyInitializer` */
    internal lateinit var lazyInitializerInterface: IrInterface
    /** `emerge.core.ArrayIndexOutOfBoundsError` */
    internal lateinit var arrayIndexOutOfBoundsErrorType: EmergeClassType
    /** `emerge.core.reflection.NamedType` */
    internal lateinit var reifiedNamedTypeClass: EmergeClassType
    /** `emerge.core.reflection.IntersectionType` */
    internal lateinit var reifiedIntersectionTypeClass: EmergeClassType
    /** `emerge.core.reflection.UnionType` */
    internal lateinit var reifiedUnionTypeClass: EmergeClassType
    /** `emerge.core.reflection.TypeArgument` */
    internal lateinit var reifiedTypeArgumentClass: EmergeClassType
    /** `emerge.core.reflection.TypeParameterPlaceholder` */
    internal lateinit var reifiedTypeParameterPlaceholderClass: EmergeClassType
    /** `emerge.core.reflection.IntersectionTemplate` */
    internal lateinit var reifiedIntersectionTemplateClass: EmergeClassType
    /** `emerge.core.reflection.UnionTemplate` */
    internal lateinit var reifiedUnionTemplateClass: EmergeClassType
    /** static `emerge.core.reflection.Type` objects, see [staticReifiedType] */
    internal val staticReifiedTypes = HashMap<String, LlvmGlobal<EmergeClassType>>()
    /** `emerge.core.reflection.Type` */
    internal lateinit var reifiedTypeInterface: IrInterface
    /** `emerge.core.reflection.intersectionOf` */
    internal lateinit var intersectionOfFn: IrFunction
    /** `emerge.core.reflection.unionOf` */
    internal lateinit var unionOfFn: IrFunction
    /** `emerge.core.reflection.withGivenMutability` */
    internal lateinit var withGivenMutabilityFn: IrFunction

    /** function bodies can be defined re-entrantly (destructors), hence a stack */
    private val typeEnvironmentStack = ArrayDeque<TypeEnvironment>()
    internal val currentTypeEnvironment: TypeEnvironment? get() = typeEnvironmentStack.lastOrNull()

    /** `emerge.core.S8 */
    internal lateinit var rawS8Clazz: IrClass
    /** `emerge.core.U8 */
    internal lateinit var rawU8Clazz: IrClass
    /** `emerge.core.S16 */
    internal lateinit var rawS16Clazz: IrClass
    /** `emerge.core.U16 */
    internal lateinit var rawU16Clazz: IrClass
    /** `emerge.core.S32 */
    internal lateinit var rawS32Clazz: IrClass
    /** `emerge.core.U32 */
    internal lateinit var rawU32Clazz: IrClass
    /** `emerge.core.64 */
    internal lateinit var rawS64Clazz: IrClass
    /** `emerge.core.U64*/
    internal lateinit var rawU64Clazz: IrClass
    /** `emerge.core.F32*/
    internal lateinit var rawF32Clazz: IrClass
    /** `emerge.core.F64*/
    internal lateinit var rawF64Clazz: IrClass
    /** `emerge.core.SWord */
    internal lateinit var rawSWordClazz: IrClass
    /** `emerge.core.UWord */
    internal lateinit var rawUWordClazz: IrClass
    /** `emerge.core.Bool */
    internal lateinit var rawBoolClazz: IrClass
    /** `emerge.core.reflection.ReflectionBaseType` */
    internal lateinit var rawReflectionBaseTypeClazz: IrClass
    /** `emerge.core.Throwable` */
    internal lateinit var throwableClazz: IrInterface
    /** `emerge.core.ArithmeticError` */
    internal lateinit var arithmeticErrorClazz: IrClass

    /** `emerge.core.Unit` */
    internal lateinit var unitType: EmergeClassType
    internal val pointerToUnitInstance: LlvmGlobal<EmergeClassType> get() = getAtomInstance(unitType.irClass)

    private val atomInstances = LinkedHashMap<EmergeClassType, LlvmGlobal<EmergeClassType>>()

    /**
     * the one static instance of the atom [atom], initialized in [complete]. Every object file that uses the atom
     * brings the instance, and the linker keeps one of them.
     */
    internal fun getAtomInstance(atom: IrClass): LlvmGlobal<EmergeClassType> = atomInstances.getOrPut(atom.llvmType) {
        val global = addGlobal(undefValue(atom.llvmType), LlvmThreadLocalMode.NOT_THREAD_LOCAL, "atom_${atom.canonicalName}", LlvmLinkage.LINK_ONCE_ODR)
        // atoms compare by identity (their equals), so their address is significant: LLVM must not merge them with
        // other globals of the same content
        Llvm.LLVMSetUnnamedAddress(global.raw, LlvmUnnamedAddr.NO_UNNAMED_ADDR)
        global
    }
    /** `emerge.platform.StackTraceCollector`, set by [registerClass] */
    internal lateinit var stackTraceCollectorType: EmergeClassType
    /** `emerge.platform.FileDescriptorPrintStream`, set by [registerClass] */
    internal lateinit var fileDescriptorPrintStreamType: EmergeClassType

    /**
     * What the runtime holds per thread so that `throw` and a panic work without a token in the signature of the
     * code that triggers them: a stack trace collector, and a stream to standard error. Emerge code cannot refer
     * to these slots; [threadInitializerFn] fills them before anything else runs on the thread.
     */
    internal val runtimeStackTraceCollectorSlot: LlvmGlobal<LlvmPointerType<out EmergeHeapAllocated>> by lazy {
        runtimeSlot("_emerge_runtime_stack_trace_collector")
    }
    internal val runtimePanicStreamSlot: LlvmGlobal<LlvmPointerType<out EmergeHeapAllocated>> by lazy {
        runtimeSlot("_emerge_runtime_panic_stream")
    }
    private fun runtimeSlot(name: String): LlvmGlobal<LlvmPointerType<out EmergeHeapAllocated>> {
        if (!ownership.ownsRuntime) {
            return declareGlobal(PointerToAnyEmergeValue, LlvmThreadLocalMode.LOCAL_DYNAMIC, name)
        }
        return addGlobal(nullValue(PointerToAnyEmergeValue), LlvmThreadLocalMode.LOCAL_DYNAMIC, name, LlvmLinkage.EXTERNAL)
    }

    /** an `emerge.core.reflection.Type` of itself */
    internal val metaReifiedTypeGlobal: LlvmGlobal<EmergeClassType> by lazy {
        addGlobal(undefValue(reifiedNamedTypeClass), LlvmThreadLocalMode.NOT_THREAD_LOCAL, "meta_reified_type")
    }

    private val emergeStructs = ArrayList<EmergeClassType>()
    private val emergeInterfaces = ArrayList<IrInterface>()
    // these are iterated over, so the order must not be random; the keys are equal only if they are identical
    private val kotlinLlvmFunctions: MutableMap<KotlinLlvmFunction<in EmergeLlvmContext, *>, KotlinLlvmFunction.DeclaredInContext<in EmergeLlvmContext, *>> = LinkedHashMap()

    private var diBuilderCache = LinkedHashMap<IrSourceFile, DiBuilder>()
    private val IrSourceFile.diBuilder: DiBuilder get() {
        return diBuilderCache.computeIfAbsent(this) { location ->
            DiBuilder(this@EmergeLlvmContext, module, location.path)
        }
    }

    /**
     * For types from modules that another object file holds. They have to be described when code refers to them, but
     * the source files they are declared in are not among those that this object file is compiled from.
     */
    private val foreignTypesDiBuilderCache = LinkedHashMap<IrSourceFile, DiBuilder>()
    private fun getForeignTypesDiBuilder(file: IrSourceFile): DiBuilder {
        return foreignTypesDiBuilderCache.computeIfAbsent(file) {
            DiBuilder(this, module, it.path, LlvmDwarfEmissionKind.None)
        }
    }

    private val nSymbolsByDesiredName = HashMap<String, Int>()
    /**
     * Different functions can have the same mangled name, e.g. when they differ only in the bounds of their type
     * parameters. For such, this method returns distinct names. It returns the same ones in all object files that refer to
     * the functions, because elements of the same package are always registered in the same order.
     */
    private fun uniqueSymbolName(desiredName: String): String {
        val nth = nSymbolsByDesiredName.merge(desiredName, 1, Int::plus)!!
        return if (nth == 1) desiredName else "$desiredName.$nth"
    }

    fun registerBaseType(type: IrBaseType) {
        when (type) {
            is IrInterface -> {
                emergeInterfaces.add(type)
                when (type.canonicalName) {
                    EmergeConstants.CoreModule.THROWABLE_TYPE_NAME -> throwableClazz = type
                    EmergeConstants.ReflectionModule.TYPE_TYPE_NAME -> reifiedTypeInterface = type
                    EmergeConstants.CoreModule.LAZY_INITIALIZER_TYPE_NAME -> lazyInitializerInterface = type
                }
            }
            is IrClass -> registerClass(type)
        }
    }
    
    private fun registerClass(clazz: IrClass) {
        if (clazz.rawLlvmRef != null) {
            return
        }

        when (clazz.canonicalName) {
            EmergeConstants.CoreModule.S8_TYPE_NAME -> rawS8Clazz = clazz
            EmergeConstants.CoreModule.U8_TYPE_NAME -> rawU8Clazz = clazz
            EmergeConstants.CoreModule.S16_TYPE_NAME -> rawS16Clazz = clazz
            EmergeConstants.CoreModule.U16_TYPE_NAME -> rawU16Clazz = clazz
            EmergeConstants.CoreModule.S32_TYPE_NAME -> rawS32Clazz = clazz
            EmergeConstants.CoreModule.U32_TYPE_NAME -> rawU32Clazz = clazz
            EmergeConstants.CoreModule.S64_TYPE_NAME -> rawS64Clazz = clazz
            EmergeConstants.CoreModule.U64_TYPE_NAME -> rawU64Clazz = clazz
            EmergeConstants.CoreModule.F32_TYPE_NAME -> rawF32Clazz = clazz
            EmergeConstants.CoreModule.F64_TYPE_NAME -> rawF64Clazz = clazz
            EmergeConstants.CoreModule.SWORD_TYPE_NAME -> rawSWordClazz = clazz
            EmergeConstants.CoreModule.UWORD_TYPE_NAME -> rawUWordClazz = clazz
            EmergeConstants.CoreModule.BOOL_TYPE_NAME -> rawBoolClazz = clazz
            EmergeConstants.CoreModule.ARITHMETIC_ERROR_TYPE_NAME -> arithmeticErrorClazz = clazz
            EmergeConstants.ReflectionModule.REFLECTION_BASE_TYPE_TYPE_NAME -> rawReflectionBaseTypeClazz = clazz
            EmergeConstants.CoreModule.ARRAY_TYPE_NAME -> rawArrayClazz = clazz
        }

        if (clazz.autoboxer is Autoboxer.PrimitiveType) {
            return
        }

        val structType = Llvm.LLVMStructCreateNamed(ref, clazz.llvmName)
        // register here to allow cyclic references
        clazz.rawLlvmRef = structType
        val emergeClassType = EmergeClassType.fromLlvmStructWithoutBody(
            this,
            structType,
            clazz,
        )
        clazz.llvmType = emergeClassType

        when (clazz.canonicalName.toString()) {
            "emerge.platform.S8Box" -> boxTypeS8 = emergeClassType
            "emerge.platform.U8Box" -> boxTypeU8 = emergeClassType
            "emerge.platform.S16Box" -> boxTypeS16 = emergeClassType
            "emerge.platform.U16Box" -> boxTypeU16 = emergeClassType
            "emerge.platform.S32Box" -> boxTypeS32 = emergeClassType
            "emerge.platform.U32Box" -> boxTypeU32 = emergeClassType
            "emerge.platform.S64Box" -> boxTypeS64 = emergeClassType
            "emerge.platform.U64Box" -> boxTypeU64 = emergeClassType
            "emerge.platform.F32Box" -> boxTypeF32 = emergeClassType
            "emerge.platform.F64Box" -> boxTypeF64 = emergeClassType
            "emerge.platform.SWordBox" -> boxTypeSWord = emergeClassType
            "emerge.platform.UWordBox" -> boxTypeUWord = emergeClassType
            "emerge.platform.BoolBox" -> boxTypeBool = emergeClassType
            "emerge.platform.ReflectionBaseTypeBox" -> boxTypeReflectionBaseType = emergeClassType
            "emerge.platform.ArrayBox" -> boxTypeArray = emergeClassType
            EmergeConstants.CoreModule.WEAK_TYPE_NAME.toString() -> weakType = emergeClassType
            EmergeConstants.PlatformModule.WORLD_TYPE_NAME.toString() -> worldType = emergeClassType
            EmergeConstants.PlatformModule.STACK_TRACE_COLLECTOR_TYPE_NAME.toString() -> stackTraceCollectorType = emergeClassType
            "emerge.platform.FileDescriptorPrintStream" -> fileDescriptorPrintStreamType = emergeClassType
            "emerge.ffi.c.CPointer" -> cPointerType = emergeClassType
            "emerge.ffi.c.COpaquePointer" -> cOpaquePointerType = emergeClassType
            EmergeConstants.CoreModule.STRING_TYPE_NAME.toString() -> stringType = emergeClassType
            EmergeConstants.CoreModule.CELL_TYPE_NAME.toString() -> cellType = emergeClassType
            EmergeConstants.CoreModule.LAZY_TYPE_NAME.toString() -> lazyType = emergeClassType
            EmergeConstants.CoreModule.ARRAY_INDEX_OUT_OF_BOUNDS_ERROR_TYPE_NAME.toString() -> arrayIndexOutOfBoundsErrorType = emergeClassType
            EmergeConstants.ReflectionModule.NAMED_TYPE_TYPE_NAME.toString() -> reifiedNamedTypeClass = emergeClassType
            EmergeConstants.ReflectionModule.INTERSECTION_TYPE_TYPE_NAME.toString() -> reifiedIntersectionTypeClass = emergeClassType
            EmergeConstants.ReflectionModule.UNION_TYPE_TYPE_NAME.toString() -> reifiedUnionTypeClass = emergeClassType
            EmergeConstants.ReflectionModule.TYPE_ARGUMENT_TYPE_NAME.toString() -> reifiedTypeArgumentClass = emergeClassType
            EmergeConstants.ReflectionModule.TYPE_PARAMETER_PLACEHOLDER_TYPE_NAME.toString() -> reifiedTypeParameterPlaceholderClass = emergeClassType
            EmergeConstants.ReflectionModule.INTERSECTION_TEMPLATE_TYPE_NAME.toString() -> reifiedIntersectionTemplateClass = emergeClassType
            EmergeConstants.ReflectionModule.UNION_TEMPLATE_TYPE_NAME.toString() -> reifiedUnionTemplateClass = emergeClassType
            EmergeConstants.CoreModule.UNIT_TYPE_NAME.toString() -> unitType = emergeClassType
        }

        emergeStructs.add(emergeClassType)
    }

    fun defineClassStructure(clazz: IrClass) {
        clazz.llvmType.assureLlvmStructMembersDefined()
        val file = clazz.declaredAt.file
        clazz.llvmType.fillDiStructType(if (ownership.isOwned(clazz.canonicalName)) file.diBuilder else getForeignTypesDiBuilder(file))
    }

    private val emergeClassesByIrTypeCache: MutableMap<CanonicalElementName.BaseType, EmergeClassType> = MapMaker().weakValues().makeMap()
    internal fun getEmergeClassByIrType(irType: IrBaseType): EmergeClassType? {
        emergeClassesByIrTypeCache[irType.canonicalName]?.let { return it }
        val instance = emergeStructs.find { it.irClass.canonicalName == irType.canonicalName }
        if (instance != null) {
            emergeClassesByIrTypeCache[irType.canonicalName] = instance
        }
        return instance
    }

    private val mockFilesForInstrinsicDiBuilders: MutableMap<String, IrSourceFile> = MapMaker().weakValues().makeMap()
    fun <R : LlvmType> registerIntrinsic(fn: KotlinLlvmFunction<in EmergeLlvmContext, R>): LlvmFunction<R> {
        val rawFn = this.kotlinLlvmFunctions
            .computeIfAbsent(fn) {
                it.declareInContext(this)
            }
            .function

        @Suppress("UNCHECKED_CAST")
        return rawFn as LlvmFunction<R>
    }

    private val externalCFunctions = mutableMapOf<String, LlvmFunction<*>>()
    private val unimplementedIntrinsics = ArrayList<IrFunction>()

    /**
     * To be called when all functions of the program are registered, and before any code that calls them is generated.
     * @throws IntrinsicsNotImplementedException if there is no implementation for some of the intrinsic ones
     */
    fun verifyAllIntrinsicsImplemented(targetName: String) {
        if (unimplementedIntrinsics.isNotEmpty()) {
            throw IntrinsicsNotImplementedException(targetName, unimplementedIntrinsics.toList())
        }
    }

    /**
     * @param returnTypeOverride the return type on LLVM level. **DANGER!** there is only one intended use case for this:
     * making the constructor of core.emerge.Unit return ptr instead of void.
     */
    fun registerFunction(
        fn: IrFunction,
        returnTypeOverride: LlvmType? = null,
        symbolNameOverride: String? = null
    ): LlvmFunction<*>? {
        fn.llvmRef?.let { return it }

        val intrinsic = if (fn is IrFullyInheritedMemberFunction) null else getIntrinsic(fn)
        // intrinsics take the runtime type information only if they declare parameters for it
        val receivesReifiedTypeArguments = fn.typeParameters.isNotEmpty()
            && (intrinsic == null || intrinsic.type.parameterTypes.size == fn.parameters.size + fn.typeParameters.size)
        fn.receivesReifiedTypeArguments = receivesReifiedTypeArguments
        val llvmParameterTypes = fn.parameters.map { getReferenceSiteType(it.type) } +
            (if (receivesReifiedTypeArguments) fn.typeParameters.map { PointerToReifiedType } else emptyList())
        val coreReturnValueLlvmType = returnTypeOverride ?: when {
            fn.returnType.isUnit && !fn.returnType.isNullable -> LlvmVoidType
            !fn.returnType.isNullable && (fn.returnType as? IrSimpleType)?.baseType?.isNothing == true -> LlvmVoidType
            else  -> getReferenceSiteType(fn.returnType)
        }
        val returnLlvmType = if (fn.hasNothrowAbi) coreReturnValueLlvmType else EmergeFallibleCallResult(coreReturnValueLlvmType)
        val functionType = LlvmFunctionType(
            returnLlvmType,
            llvmParameterTypes,
        )

        if (fn is IrMemberFunction) {
            fn.llvmFunctionType = functionType
        }

        if (fn is IrFullyInheritedMemberFunction) {
            check(returnTypeOverride == null) {
                "cannot override return type on fully inherited function ${fn.canonicalName}"
            }
            check(symbolNameOverride == null) {
                "cannot override symbol name on fully inherited function ${fn.canonicalName}"
            }
            val llvmFn = registerFunction(fn.superFunction, null, null)
            llvmFn?.let { fn.llvmRef = it }
            return llvmFn
        }

        intrinsic?.let { intrinsic ->
            assert(llvmParameterTypes.size == intrinsic.type.parameterTypes.size) {
                "LLVM Function type doesn't align with backend-IR function type: LLVM has ${llvmParameterTypes.size} parameters, IR has ${intrinsic.type.parameterTypes.size}"
            }
            intrinsic.type.parameterTypes.forEachIndexed { paramIndex, intrinsicType ->
                val declaredType = llvmParameterTypes[paramIndex]
                assert(declaredType.isAssignableTo(intrinsicType)) { "${fn.canonicalName} param #$paramIndex; intrinsic $intrinsicType, declared $declaredType" }
            }
            // an intrinsic cannot name the LLVM type of a specific emerge class statically; it returns any emerge reference instead
            val returnsClassAsAnyReference = intrinsic.type.returnType == PointerToAnyEmergeValue
                && (returnLlvmType as? LlvmPointerType<*>)?.pointed is EmergeClassType
            assert(returnsClassAsAnyReference || intrinsic.type.returnType.isAssignableTo(returnLlvmType)) {
                "${fn.canonicalName} return type; intrinsic ${intrinsic.type.returnType}, declared $returnLlvmType"
            }

            fn.llvmRef = intrinsic
            fn.llvmName = intrinsic.name
            if (fn is IrMemberFunction) {
                fn.llvmFunctionType = intrinsic.type
            }
            return intrinsic
        }

        if (fn.isIntrinsicWithoutImplementation) {
            unimplementedIntrinsics.add(fn)
        }

        if (fn.implementation == IrFunction.Implementation.ABSTRACT || fn.isAlwaysReplacedOnInvocation) {
            // there is nothing to call
            return null
        }

        if (symbolNameOverride != null) {
            fn.llvmName = symbolNameOverride
        } else if (!fn.isExternalC) {
            fn.llvmName = uniqueSymbolName(fn.llvmName)
        }
        if (fn.isExternalC) {
            val existing = externalCFunctions[fn.llvmName]
            if (existing != null) {
                if (existing.type != functionType) {
                    throw CodeGenerationException("Conflicting external(C) declarations for ${fn.llvmName}: ${existing.type} and $functionType")
                }
                fn.llvmRef = existing
                return existing
            }
        }
        val rawRef = Llvm.LLVMAddFunction(module, fn.llvmName, functionType.getRawInContext(this))
        if (!fn.isExternalC) {
            assureHasSymbolName(rawRef, fn.llvmName)
        }
        fn.llvmRef = LlvmFunction(
            LlvmConstant(rawRef, LlvmFunctionAddressType),
            functionType,
        )
        if (fn.isExternalC) {
            externalCFunctions[fn.llvmName] = fn.llvmRef!!
        }
        fn.llvmRef!!.addAttributeToFunction(LlvmFunctionAttribute.FramePointerAll)
        fn.llvmRef!!.addAttributeToFunction(LlvmFunctionAttribute.UnwindTableAsync)
        fn.llvmRef!!.addAttributeToFunction(LlvmFunctionAttribute.NoUnwind) // emerge doesn't use unwinding as of now

        // LLVM allows this only on functions that have a body in this module
        if (!fn.isExternalC && ownership.isOwned(fn.canonicalName)) {
            val diBuilder = fn.declaredAt.file.diBuilder
            // this is necessary even without full debuginfo because the source locations need a scope to attach to
            // however, the subroutine type is unnecessary for that
            val subroutinetype = if (emitDebugInfo) {
                diBuilder.createSubroutineType((listOf(coreReturnValueLlvmType) + llvmParameterTypes).mapIndexed { index, paramLlvmType ->
                    paramLlvmType.getDiType(diBuilder)
                })
            } else {
                diBuilder.createSubroutineType(emptyList())
            }

            fn.llvmRef!!.diFunction = diBuilder.createFunction(
                name = fn.canonicalName.toString(),
                linkageName = fn.llvmName,
                fn.declaredAt.lineNumber,
                subroutinetype,
            )
        }

        fn.parameters.zip(llvmParameterTypes).forEachIndexed { index, (param, llvmParamType) ->
            val paramLlvmRawValue = Llvm.LLVMGetParam(rawRef, index)
            LlvmValue.setName(paramLlvmRawValue, param.name)
            val asDslValue = LlvmValue(paramLlvmRawValue, llvmParamType)
            param.emitRead = { asDslValue }
            param.emitWrite = {
                throw CodeGenerationException("illegal IR - cannot write to function parameters")
            }
        }
        if (receivesReifiedTypeArguments) {
            fn.reifiedTypeArgumentValues = fn.typeParameters.mapIndexed { index, parameter ->
                val raw = Llvm.LLVMGetParam(rawRef, fn.parameters.size + index)
                LlvmValue.setName(raw, "reified_${parameter.name}")
                parameter to LlvmValue(raw, PointerToReifiedType)
            }.toMap()
        }

        if (fn.canonicalName.toString() == EmergeConstants.ReflectionModule.INTERSECTION_OF_FN_NAME.toString()) {
            intersectionOfFn = fn
        }

        if (fn.canonicalName.toString() == EmergeConstants.ReflectionModule.UNION_OF_FN_NAME.toString()) {
            unionOfFn = fn
        }

        if (fn.canonicalName.toString() == EmergeConstants.ReflectionModule.WITH_GIVEN_MUTABILITY_FN_NAME.toString()) {
            withGivenMutabilityFn = fn
        }

        val moduleOfMain = (fn.canonicalName.parent as? CanonicalElementName.Package)
            ?.let { packageOfFn -> ownership.ownedModules.firstOrNull { it.name.containsOrEquals(packageOfFn) }?.name }
        if (fn.canonicalName.simpleName == "main" && fn !is IrMemberFunction && moduleOfMain != null && (entrypointModule == null || moduleOfMain == entrypointModule)) {
            if (hasMainFunction) {
                throw CodeGenerationException("Found multiple main functions in $moduleOfMain!")
            }
            if (fn.typeParameters.isNotEmpty()) {
                throw CodeGenerationException("Main function ${fn.canonicalName} must not be generic")
            }
            val mainParameters = fn.parameters.map { parameter ->
                val kind = classifyMainParameter(parameter.type)
                    ?: throw CodeGenerationException("Main function ${fn.canonicalName} has an unsupported parameter type: ${parameter.type}")
                EmergeMainParameter(kind, parameter.type)
            }
            if (mainParameters.map { it.kind }.distinct().size != mainParameters.size) {
                throw CodeGenerationException("Main function ${fn.canonicalName} declares the same parameter kind more than once")
            }
            mainFunctionParameters = mainParameters
            if (!fn.returnType.isUnit) {
                throw CodeGenerationException("Main function ${fn.canonicalName} must return Unit")
            }

            @Suppress("UNCHECKED_CAST")
            this.mainFunction = fn.llvmRef as LlvmFunction<*>
            mainFunctionModule = moduleOfMain
        }

        if (fn.canonicalName.parent.toString() == "emerge.platform") {
            if (fn.canonicalName.simpleName == "printStackTraceToStandardError" && fn.parameters.size == 1) {
                printStackTraceToStdErrFunction = fn.llvmRef!!
            }
        }
        if (fn.canonicalName == EmergeConstants.UnwindModule.FILL_STACK_TRACE_WITH_COLLECTOR_FN_NAME) {
            fillStackTraceUsingCollectorFunction = fn.llvmRef!!
        }
        if (fn.canonicalName.parent.toString() == "emerge.std.coresupport") {
            if (fn.canonicalName.simpleName == "printTo" && fn.parameters.size == 3) {
                val firstParamType = fn.parameters[0].type
                val secondParamType = fn.parameters[1].type
                if (firstParamType is IrSimpleType && firstParamType.baseType.canonicalName == EmergeConstants.CoreModule.THROWABLE_TYPE_NAME
                    && secondParamType is IrSimpleType && secondParamType.baseType.canonicalName.toString() == "emerge.std.io.PrintStream") {
                    val returnType = fn.returnType
                    if (returnType !is IrSimpleType || returnType.baseType.canonicalName != EmergeConstants.CoreModule.UNIT_TYPE_NAME) {
                        throw CodeGenerationException("emerge.std.coresupport.prinTo(Throwable, PrintStream) must return Unit")
                    }
                    printThrowableFunction = fn.llvmRef!!
                }
            }
        }

        return fn.llvmRef!!
    }

    /**
     * the functions that assure the initialization of the global variables that need code to be initialized,
     * by the package of the variable and in the order the variables were registered. Doesn't include the variables that
     * are defined in another object file.
     */
    private val globalVariableInitializers = LinkedHashMap<CanonicalElementName.Package, MutableList<KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType>>>()

    private fun <T : LlvmType> defineOrDeclareThreadLocal(
        owner: IrGlobalVariable,
        name: String,
        type: T,
        initialValue: () -> LlvmValue<*>,
    ): LlvmGlobal<T> {
        if (!ownership.isOwned(owner.name)) {
            return declareGlobal(type, LlvmThreadLocalMode.LOCAL_DYNAMIC, name)
        }
        return addGlobal(LlvmConstant(initialValue().raw, type), LlvmThreadLocalMode.LOCAL_DYNAMIC, name, LlvmLinkage.EXTERNAL)
    }

    /**
     * Global variables that are initialized to a literal need no code, they are initialized by the loader.
     * All others are initialized on first access: the initializer of a global variable can depend on any other
     * global variable (also through the functions it calls), so there is no order that could be determined upfront.
     * The thread initializer accesses all of them, so all globals are initialized by the time `main` runs.
     */
    fun registerGlobal(global: IrGlobalVariable) {
        val globalType = getReferenceSiteType(global.declaration.type)
        val name = uniqueSymbolName(global.name.toString())

        if (!global.needsCodeToInitialize) {
            val allocation = defineOrDeclareThreadLocal(global, name, globalType) {
                val literal = literalConstant(global.initializer)
                    ?: throw CodeGenerationException(
                        "The frontend says that the global variable $name needs no code to be initialized, " +
                            "but its initializer is not a literal: ${global.initializer}. This is a bug in the compiler."
                    )
                if (literal.type.getRawInContext(this).pointer != globalType.getRawInContext(this).pointer) {
                    throw CodeGenerationException(
                        "The initializer of the global variable $name is of type ${literal.type}, but the variable is of type $globalType. " +
                            "This is a bug in the compiler."
                    )
                }
                literal
            }
            global.declaration.emitRead = {
                allocation.dereference()
            }
            global.declaration.emitWrite = { newValue ->
                store(newValue, allocation)
            }
            return
        }

        val allocation = defineOrDeclareThreadLocal(global, name, globalType) { nullValue(globalType) }
        val initState = defineOrDeclareThreadLocal(global, "$name\$initState", LlvmS8Type) { s8(GLOBAL_INIT_STATE_UNINITIALIZED) }
        val assureInitializedFn = if (ownership.isOwned(global.name)) {
            defineGlobalInitializer(global, name, allocation, initState)
        } else {
            declareFunction("$name\$init", LlvmFunctionType(LlvmVoidType, emptyList()))
        }

        val emitAssureInitialized: BasicBlockBuilder<EmergeLlvmContext, *>.() -> Unit = {
            conditionalBranch(
                condition = icmp(initState.dereference(), LlvmIntPredicate.NOT_EQUAL, context.s8(GLOBAL_INIT_STATE_INITIALIZED)),
                ifTrue = {
                    call(assureInitializedFn, emptyList())
                    concludeBranch()
                },
            )
        }
        global.declaration.emitRead = {
            emitAssureInitialized()
            allocation.dereference()
        }
        global.declaration.emitWrite = { newValue ->
            // otherwise the initializer would overwrite the value written here, later
            emitAssureInitialized()
            store(newValue, allocation)
        }
    }

    /**
     * @return a function that evaluates the initializer of [global], unless that has already happened on the current thread
     */
    private fun defineGlobalInitializer(
        global: IrGlobalVariable,
        name: String,
        allocation: LlvmGlobal<LlvmType>,
        initState: LlvmGlobal<LlvmS8Type>,
    ): LlvmFunction<LlvmVoidType> {
        val runInitializerFn = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeFallibleCallResult.OfVoid>(
            "$name\$initializer",
            EmergeFallibleCallResult.OfVoid,
        ) {
            body {
                (this as BasicBlockBuilder<EmergeLlvmContext, LlvmType>)
                val initResult = emitExpressionCode(
                    global.initializer,
                    IrSimpleTypeImpl(context.unitType.irClass, IrTypeMutability.READONLY, false),
                    functionHasNothrowAbi = false,
                    expressionResultUsed = true,
                    null,
                )
                when (initResult) {
                    is ExpressionResult.Value -> {
                        store(initResult.value, allocation)
                        retFallibleVoid()
                    }
                    is ExpressionResult.Terminated -> initResult.termination
                }
            }
        }

        val assureInitializedFn = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmVoidType>(
            "$name\$init",
            LlvmVoidType,
            LlvmLinkage.EXTERNAL,
        ) {
            body {
                val stateOnEntry = initState.dereference()
                conditionalBranch(
                    condition = icmp(stateOnEntry, LlvmIntPredicate.EQUAL, context.s8(GLOBAL_INIT_STATE_INITIALIZED)),
                    ifTrue = { retVoid() },
                )
                conditionalBranch(
                    condition = icmp(stateOnEntry, LlvmIntPredicate.EQUAL, context.s8(GLOBAL_INIT_STATE_IN_PROGRESS)),
                    ifTrue = {
                        // printing the stack trace accesses global variables, too. Should that lead back here,
                        // the FAILED state stops the recursion
                        store(context.s8(GLOBAL_INIT_STATE_FAILED), initState)
                        inlinePanic("circular initialization of global variable $name")
                    },
                )
                conditionalBranch(
                    condition = icmp(stateOnEntry, LlvmIntPredicate.EQUAL, context.s8(GLOBAL_INIT_STATE_FAILED)),
                    ifTrue = {
                        inlinePanicWithoutStackTrace("circular initialization of global variable $name")
                    },
                )

                store(context.s8(GLOBAL_INIT_STATE_IN_PROGRESS), initState)
                callIntrinsic(runInitializerFn, emptyList()).abortOnException { exceptionPtr ->
                    callIntrinsic(panicOnThrowable, listOf(exceptionPtr))
                    unreachable()
                }
                store(context.s8(GLOBAL_INIT_STATE_INITIALIZED), initState)
                retVoid()
            }
        }
        globalVariableInitializers.computeIfAbsent(global.name.parent) { ArrayList() }.add(assureInitializedFn)
        return registerIntrinsic(assureInitializedFn)
    }

    private val EmergeClassType.hasConstructorAndDestructor: Boolean
        get() = irClass.autoboxer?.omitConstructorAndDestructor != true && irClass.canonicalName.toString() != "emerge.core.Array"

    private var structConstructorsRegistered: Boolean = false
    private fun assureStructConstructorsRegistered() {
        if (structConstructorsRegistered) {
            return
        }
        structConstructorsRegistered = true
        emergeStructs
            .asSequence()
            .filter { it.hasConstructorAndDestructor }
            .forEach {
                // TODO: this handling is wonky, needs more conceptual work
                // the code will convert a return value of Unit to LLvmVoidType. That is correct except for this one
                // function -> adapt
                val returnTypeOverride = if (it == unitType) PointerToAnyEmergeValue else null
                val ref = registerFunction(it.irClass.constructor, returnTypeOverride)
                it.irClass.constructor.llvmRef = ref

                registerFunction(it.irClass.destructor)
                if (ownership.isOwned(it.irClass.canonicalName)) {
                    defineFunctionBody(it.irClass.destructor)
                }
            }
    }

    fun defineFunctionBody(fn: IrFunction) {
        if (getIntrinsic(fn) != null) {
            return
        }
        if (fn is IrFullyInheritedMemberFunction) {
            // re-uses code of super fn
            return
        }

        val body = fn.body!!
        val llvmFunction = fn.llvmRef ?: throw CodeGenerationException("You must register the functions through ${this::registerFunction.name} first to handle cyclic references (especially important for recursion): ${fn.canonicalName}")
        if (fn.bodyDefined) {
            throw CodeGenerationException("Cannot define body for function ${fn.canonicalName} multiple times!")
        }

        assureStructConstructorsRegistered()

        val diBuilder = fn.declaredAt.file.diBuilder
        typeEnvironmentStack.addLast(TypeEnvironment(fn))
        try {
            fillBodyWithTypeEnvironment(fn, body, llvmFunction, diBuilder)
        } finally {
            typeEnvironmentStack.removeLast()
        }
    }

    private fun fillBodyWithTypeEnvironment(fn: IrFunction, body: IrCodeChunk, llvmFunction: LlvmFunction<*>, diBuilder: DiBuilder) {
        BasicBlockBuilder.fillBody(this, llvmFunction, diBuilder, llvmFunction.diFunction!!) {
            if (emitDebugInfo) {
                fn.parameters.zip(llvmFunction.type.parameterTypes).forEachIndexed { index, (param, llvmParamType) ->
                    val diParam = diBuilder.createSubroutineParameter(
                        fn.llvmRef!!.diFunction!!,
                        param.name,
                        (index + 1).toUInt(),
                        param.declaredAt.lineNumber,
                        llvmParamType.getDiType(diBuilder),
                        false,
                        NativeI32FlagGroup(),
                    )
                    dbg_value(param.emitRead!!(), diParam, diBuilder.createExpression())
                }
            }

            when (val codeResult = emitCode(body, fn.returnType, fn.hasNothrowAbi, false, null)) {
                is ExecutableResult.ExecutionOngoing,
                is ExpressionResult.Value -> {
                    if (fn.hasNothrowAbi) {
                        (this as BasicBlockBuilder<*, LlvmVoidType>).retVoid()
                    } else {
                        (this as BasicBlockBuilder<*, EmergeFallibleCallResult.OfVoid>).retFallibleVoid()
                    }
                }
                is ExpressionResult.Terminated -> {
                    codeResult.termination
                }
            }
        }
    }

    /**
     * Initializes all global variables of the current thread that are not initialized yet. Panics if an
     * initializer throws.
     */
    internal val threadInitializerFn: KotlinLlvmFunction<EmergeLlvmContext, LlvmVoidType> = KotlinLlvmFunction.define(
        "_emerge_thread_init",
        LlvmVoidType,
    ) {
        body {
            // first, so that the initializers of the global variables can throw and panic
            fun construct(type: EmergeClassType, arguments: List<LlvmValue<*>>): LlvmValue<LlvmPointerType<out EmergeHeapAllocated>> {
                val result = call(type.irClass.constructor.llvmRef!!, arguments)
                val instance = if (result.type is EmergeFallibleCallResult<*>) {
                    @Suppress("UNCHECKED_CAST")
                    (result as LlvmValue<EmergeFallibleCallResult<LlvmType>>).abortOnException { exceptionPtr ->
                        callIntrinsic(panicOnThrowable, listOf(exceptionPtr))
                        unreachable()
                    }
                } else result
                return instance.reinterpretAs(PointerToAnyEmergeValue)
            }
            store(construct(stackTraceCollectorType, emptyList()), runtimeStackTraceCollectorSlot)
            store(construct(fileDescriptorPrintStreamType, listOf(s32(2))), runtimePanicStreamSlot)

            call(context.declareFunction(RuntimeSymbols.INITIALIZE_ALL_MODULES, LlvmFunctionType(LlvmVoidType, emptyList())), emptyList())
            retVoid()
        }
    }

    /**
     * Defines the functions that the object file generated for linking calls, see [RuntimeSymbols.INITIALIZE_ALL_MODULES]
     */
    private fun defineModuleInitializers() {
        for (module in ownership.ownedModules) {
            val initializers = module.packages.flatMap { globalVariableInitializers[it.name] ?: emptyList() }
            registerIntrinsic(KotlinLlvmFunction.define<EmergeLlvmContext, _>(
                RuntimeSymbols.moduleInitializer(module.name),
                LlvmVoidType,
                LlvmLinkage.EXTERNAL,
            ) {
                body {
                    for (assureInitializedFn in initializers) {
                        callIntrinsic(assureInitializedFn, emptyList())
                    }
                    retVoid()
                }
            })
        }
    }

    /**
     * Other object files refer to the typeinfo of the types that this one owns, so all of it has to be there, whether
     * it is used here or not.
     */
    private fun defineOwnedTypeinfo() {
        emergeStructs
            .filter { ownership.isOwned(it.irClass.canonicalName) }
            .forEach {
                if (it.irClass.autoboxer is Autoboxer.CFfiPointerType) {
                    // an intrinsic; assureStructConstructorsRegistered skips it
                    registerFunction(it.irClass.destructor)
                }
                typeinfoPointerOf(it.irClass)
            }
        emergeInterfaces
            .filter { ownership.isOwned(it.canonicalName) }
            .forEach { it.typeinfoHolder.getTypeinfoInContext(this) }
        if (ownership.ownsRuntime) {
            runtimeTypeinfo.forEach { it.provide(this) }
        }
    }

    private var completed = false
    fun complete() {
        if (completed) {
            return
        }
        completed = true

        assureStructConstructorsRegistered()
        emergeStructs
            .filter { it.hasConstructorAndDestructor && ownership.isOwned(it.irClass.canonicalName) }
            .forEach { defineFunctionBody(it.irClass.constructor) }

        defineOwnedTypeinfo()
        defineModuleInitializers()

        val metaReifiedTypeArgs = addGlobal(
            EmergeReferenceArrayType.buildConstantIn(
            this,
            emptyList<Nothing>(),
            metaReifiedTypeGlobal,
            { throw RuntimeException("unreachable") },
            ),
            LlvmThreadLocalMode.NOT_THREAD_LOCAL,
            "meta_reified_type_args",
        )
        Llvm.LLVMSetInitializer(metaReifiedTypeGlobal.raw, reifiedNamedTypeClass.buildStaticConstant(mapOf(
            reifiedNamedTypeClass.irClass.fieldOfMemberVariable("baseType") to reifiedNamedTypeClass.getTypeinfoInContext(this).static,
            reifiedNamedTypeClass.irClass.fieldOfMemberVariable("nullable") to i1(false),
            reifiedNamedTypeClass.irClass.fieldOfMemberVariable("mutability") to u8(EmergeConstants.ReflectionModule.MUTABILITY_CONST),
            reifiedNamedTypeClass.irClass.fieldOfMemberVariable("arguments") to buildConstantSliceOf(metaReifiedTypeArgs, 0),
        )).raw)

        // each intrinsic can introduce new ones that it references, loop until all are known
        val defined: MutableSet<KotlinLlvmFunction<*, *>> = Collections.newSetFromMap(IdentityHashMap())
        while (true) {
            // registering the functions of other modules declares all the intrinsics among them; only some are needed here
            // toList: the entries of the map become invalid when functions get added while the bodies are generated
            val newlyNeeded = kotlinLlvmFunctions.toList().filter { (intrinsic, inContext) ->
                intrinsic !in defined && (intrinsic.linkage == LlvmLinkage.EXTERNAL || inContext.function.isUsed)
            }
            if (newlyNeeded.isEmpty()) {
                break
            }
            for ((intrinsic, inContext) in newlyNeeded) {
                inContext.defineBody()
                defined.add(intrinsic)
            }
        }
        // only now all the atoms that are in use are known; the bodies of intrinsics can refer to further ones
        atomInstances.forEach { (atomType, global) ->
            Llvm.LLVMSetInitializer(global.raw, atomType.buildStaticConstant(emptyMap()).raw)
        }

        kotlinLlvmFunctions.entries
            .filter { (intrinsic, _) -> intrinsic !in defined }
            .forEach { (_, inContext) -> Llvm.LLVMDeleteFunction(inContext.function.address.raw) }

        addDebugInfoModuleFlags()

        diBuilderCache.values.forEach { it.diFinalize() }
        foreignTypesDiBuilderCache.values.forEach { it.diFinalize() }
    }

    override fun close() {
        diBuilderCache.values.forEach { it.close() }
        diBuilderCache.clear()
        foreignTypesDiBuilderCache.values.forEach { it.close() }
        foreignTypesDiBuilderCache.clear()
        super.close()
    }

    /**
     * @return the [LlvmType] of the given emerge type, for use in the reference location. This is
     * [LlvmPointerType] for all structural/heap-allocated types, and an LLVM value type for the emerge value types.
     */
    fun getReferenceSiteType(type: IrType, forceBoxed: Boolean = false): LlvmType {
        if (type is IrParameterizedType && type.simpleType.baseType.canonicalName.toString() == "emerge.ffi.c.CPointer") {
            return LlvmPointerType(getReferenceSiteType(type.arguments.values.single().type))
        }

        val baseType: IrBaseType = when (type) {
            is IrSimpleType -> type.baseType
            is IrParameterizedType -> type.simpleType.baseType
            is IrGenericTypeReference -> {
                if (type.autoboxer === Autoboxer.ArraySlice) {
                    return Autoboxer.ArraySlice.getReferenceSiteType(this, type, forceBoxed)
                }
                return getReferenceSiteType(type.effectiveBound)
            }
            is IrIntersectionType -> return type.representativeComponent?.let { getReferenceSiteType(it, forceBoxed) }
                ?: pointerTo(getAllocationSiteType(type))
            // a union value is a reference to an object of any of the component types; value types are boxed
            is IrUnionType -> return pointerTo(getAllocationSiteType(type))
        }

        baseType.autoboxer?.let { return it.getReferenceSiteType(this, type, forceBoxed) }
        /*if (baseType.isNothing && !type.isNullable) {
            return LlvmVoidType
        }*/

        return pointerTo(getAllocationSiteType(type))
    }

    /**
     * @return for array types: the type of the array object that holds the elements, as far as statically known.
     * [EmergeArrayBaseType] if the element type is not known well enough; then the elements have to be accessed
     * through the vtable of the array object.
     */
    fun getArrayObjectType(arrayType: IrType): LlvmType {
        val component = when (arrayType) {
            is IrGenericTypeReference -> return getArrayObjectType(arrayType.effectiveBound)
            is IrParameterizedType -> arrayType.arguments.values.single()
            else -> return EmergeArrayBaseType
        }
        if (component.variance == IrTypeVariance.IN) {
            return EmergeArrayBaseType
        }

        val elementBaseType = component.type.boundBaseTypeOrNull()
            ?: return EmergeArrayBaseType

        val layout = getArrayObjectTypeOfExactElement(elementBaseType, component.type.isNullable)
        if (component.variance == IrTypeVariance.INVARIANT && component.type !is IrGenericTypeReference) {
            return layout
        }

        // the runtime element type can be a subtype, the layout must be the same for all of them
        if (elementBaseType !is IrClass || layout !== getArrayObjectTypeOfExactElement(elementBaseType, isNullable = false)) {
            return EmergeArrayBaseType
        }

        return layout
    }

    /**
     * @return the array object type for arrays whose elements are exactly of [elementBaseType] (no subtypes).
     * Must agree with [arrayElementLayoutKindOf], which picks the layout at runtime.
     */
    internal fun getArrayObjectTypeOfExactElement(elementBaseType: IrBaseType, isNullable: Boolean): LlvmType {
        if (elementBaseType.autoboxer === Autoboxer.ArraySlice) {
            // nullable arrays are slices, too
            return EmergeSliceArrayType
        }

        if (isNullable) {
            // nullable value types are boxed
            return EmergeReferenceArrayType
        }

        if (elementBaseType.autoboxer === Autoboxer.ReflectionBaseType) {
            return PointerToEmergeArrayOfPointersToTypeInfoType.pointed
        }

        return when (elementBaseType.canonicalName.toString()) {
            "emerge.core.S8" -> EmergeS8ArrayType
            "emerge.core.U8" -> EmergeU8ArrayType
            "emerge.core.S16" -> EmergeS16ArrayType
            "emerge.core.U16" -> EmergeU16ArrayType
            "emerge.core.S32" -> EmergeS32ArrayType
            "emerge.core.U32" -> EmergeU32ArrayType
            "emerge.core.S64" -> EmergeS64ArrayType
            "emerge.core.U64" -> EmergeU64ArrayType
            "emerge.core.SWord" -> EmergeSWordArrayType
            "emerge.core.UWord" -> EmergeUWordArrayType
            "emerge.core.Bool" -> EmergeBooleanArrayType
            else -> EmergeReferenceArrayType
        }
    }

    fun getAllocationSiteType(type: IrType): LlvmType {
        type.autoboxer?.let { return it.unboxedType }
        when (type) {
            is IrGenericTypeReference -> return getAllocationSiteType(type.effectiveBound)
            is IrParameterizedType -> when (type.simpleType.baseType.canonicalName.toString()) {
                "emerge.ffi.c.CPointer" -> {
                    val componentType = getAllocationSiteType(type.arguments.values.single().type)
                    return LlvmPointerType(componentType)
                }

                "emerge.ffi.c.CValue" -> {
                    // TODO: any logic needed?
                    val componentType = type.arguments.values.single()
                    return getAllocationSiteType(componentType.type)
                }

                else -> return getAllocationSiteType(type.simpleType)
            }
            is IrSimpleType -> {
                return when(type.baseType) {
                    is IrIntrinsicType -> when (type.baseType.canonicalName.toString()) {
                        "emerge.core.Any",
                        "emerge.core.Unit",
                        "emerge.core.Nothing" -> EmergeHeapAllocatedValueBaseType
                        else -> throw CodeGenerationException("Missing allocation-site representation for this intrinsic type: $type")
                    }
                    is IrInterface -> EmergeHeapAllocatedValueBaseType
                    else -> (type.baseType as IrClass).llvmType
                }

                // there are no other possibilities AFAICT right now
            }
            is IrIntersectionType -> return type.representativeComponent?.let(::getAllocationSiteType)
                ?: EmergeHeapAllocatedValueBaseType
            is IrUnionType -> return EmergeHeapAllocatedValueBaseType
        }
    }

    /**
     * `UWord.fromString` and `SWord.fromString` have no implementation of their own: they use the private
     * `fromString(string, base, typeName)` of the 32- or 64-bit type of the same signedness, whichever is as wide as a
     * word on the target. See [buildWordFromStringFn].
     */
    private fun getWordFromStringImplementation(fn: IrBaseTypeFunction): LlvmFunction<*>? {
        val wordType = when (fn.ownerBaseType.canonicalName) {
            EmergeConstants.CoreModule.UWORD_TYPE_NAME -> EmergeUWordType
            EmergeConstants.CoreModule.SWORD_TYPE_NAME -> EmergeSWordType
            else -> return null
        }
        val implementingClass = when (val nBits = wordType.getNBitsInContext(this)) {
            32u -> if (wordType.isSigned) rawS32Clazz else rawU32Clazz
            64u -> if (wordType.isSigned) rawS64Clazz else rawU64Clazz
            else -> throw CodeGenerationException("Unsupported word size: $nBits bits")
        }

        val implementation = implementingClass.memberFunctions
            .single { it.canonicalName.simpleName == fn.canonicalName.simpleName && it.parameterCount == fn.parameters.size + 1 }
            .overloads
            .single()

        return registerIntrinsic(buildWordFromStringFn(
            fn.canonicalName.toString(),
            wordType,
            fn.ownerBaseType.canonicalName.simpleName,
            registerFunction(implementation)!!,
        ))
    }

    private fun getIntrinsic(fn: IrFunction): LlvmFunction<*>? {
        var intrinsic: LlvmFunction<*>? = null

        if (intrinsic == null && fn.canonicalName.parent == CanonicalElementName.Package(listOf("emerge", "core", "safemath")) && fn.parameters.size == 2) {
            intrinsic = safemathFns[fn.canonicalName.simpleName]
                ?.get(fn.parameters.first().type.findSimpleTypeBound().baseType.canonicalName.simpleName)
                ?.let { registerIntrinsic(it) }
        }

        if (intrinsic == null && fn.canonicalName.parent == CanonicalElementName.Package(listOf("emerge", "platform")) && fn.canonicalName.simpleName == "panic") {
            if (fn.parameters.size == 1) {
                val paramType = fn.parameters.single().type.findSimpleTypeBound().baseType
                if (paramType.canonicalName.simpleName == "String") {
                    intrinsic = registerIntrinsic(panicOnString)
                }
                if (paramType.canonicalName.simpleName == EmergeConstants.CoreModule.THROWABLE_TYPE_NAME.simpleName) {
                    intrinsic = registerIntrinsic(panicOnThrowable)
                }
            }
        }

        if (intrinsic == null && fn is IrBaseTypeFunction && fn.implementation == IrFunction.Implementation.INTRINSIC && fn.canonicalName.simpleName == "fromString") {
            intrinsic = getWordFromStringImplementation(fn)
        }

        if (intrinsic == null && fn is IrBaseTypeFunction) {
            val autoboxer = fn.ownerBaseType.autoboxer
            if (autoboxer is Autoboxer.CFfiPointerType) {
                if (fn.canonicalName.simpleName == "\$constructor") {
                    intrinsic = autoboxer.getConstructorIntrinsic(this, fn.canonicalName)
                }
                if (fn.canonicalName.simpleName == "\$destructor") {
                    intrinsic = autoboxer.getDestructorIntrinsic(this)
                }
            }
        }

        if (intrinsic == null && fn.implementation != IrFunction.Implementation.EMERGE) {
            // overloads share the canonical name, e.g. the intrinsic Array::getAtIndex(UWord) and Array::getAtIndex(UWordRange)
            intrinsic = intrinsicFunctions[fn.canonicalName.toString()]?.let {
                this.registerIntrinsic(it as KotlinLlvmFunction<in EmergeLlvmContext, *>)
            }
        }

        return intrinsic
    }

    companion object {
        fun createDoAndDispose(
            target: LlvmTarget,
            emitDebugInfo: Boolean,
            ownership: ModuleOwnership = ModuleOwnership.EVERYTHING,
            entrypointModule: CanonicalElementName.Package? = null,
            action: (EmergeLlvmContext) -> Unit,
        ) {
            return EmergeLlvmContext(target, emitDebugInfo, ownership, entrypointModule).use(action)
        }
    }
}

/**
 * Calls [implementation], the `fromString(string, base, typeName)` of the 32- or 64-bit type that is as wide as
 * [wordType] on the target, with [typeName], and passes its result on as a [wordType]. Always inlined and free of
 * branches, so it costs nothing at runtime.
 */
private fun buildWordFromStringFn(
    name: String,
    wordType: EmergeWordBaseType,
    typeName: String,
    implementation: LlvmFunction<*>,
) = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<EmergeWordBaseType>>(
    name,
    EmergeFallibleCallResult.WithValue(wordType),
) {
    functionAttribute(LlvmFunctionAttribute.AlwaysInline)
    functionAttribute(LlvmFunctionAttribute.NoUnwind)

    val string by param(implementation.type.parameterTypes[0])
    val base by param(implementation.type.parameterTypes[1])

    body {
        @Suppress("UNCHECKED_CAST")
        val implementationResult = call(implementation, listOf(string, base, context.emergeStringLiteral(typeName))) as LlvmValue<EmergeFallibleCallResult.WithValue<LlvmType>>
        val exceptionPtr = extractValue(implementationResult) { exceptionPtr }
        val value = extractValue(implementationResult) { returnValue }.reinterpretAs(wordType)

        val resultType = EmergeFallibleCallResult.WithValue(wordType)
        @Suppress("UNCHECKED_CAST")
        var result = resultType.buildConstantIn(context) {
            setPoison(resultType.returnValue)
            setNull(resultType.exceptionPtr)
        } as LlvmValue<EmergeFallibleCallResult.WithValue<EmergeWordBaseType>>
        result = insertValue(result, exceptionPtr) { this.exceptionPtr }
        result = insertValue(result, value) { this.returnValue }
        ret(result)
    }
}

/**
 * Kept out-of-line so that the code for printing the panic isn't duplicated at every allocation site.
 */
private val heapAllocateOrPanic = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<LlvmVoidType>>(
    "emerge.platform.heapAllocateOrPanic",
    pointerTo(LlvmVoidType),
) {
    val nBytes by param(EmergeUWordType)
    body {
        val allocationPointer = call(context.allocateFunction, listOf(nBytes))
        conditionalBranch(
            condition = isNull(allocationPointer),
            ifTrue = {
                inlinePanic("out of memory")
            },
        )
        ret(allocationPointer)
    }
}

/**
 * Allocates [nBytes] bytes on the heap, panicking if [EmergeLlvmContext.allocateFunction] returns `null`.
 */
internal fun BasicBlockBuilder<EmergeLlvmContext, *>.heapAllocate(nBytes: LlvmValue<EmergeUWordType>): LlvmValue<LlvmPointerType<LlvmVoidType>> {
    return callIntrinsic(heapAllocateOrPanic, listOf(nBytes))
}

/**
 * Allocates [T].[sizeof] bytes on the heap, panicking if out of memory
 */
fun <T : LlvmType> BasicBlockBuilder<EmergeLlvmContext, *>.heapAllocate(type: T, memset: Byte? = 0): LlvmValue<LlvmPointerType<T>> {
    val size = type.sizeof()
    val allocation = heapAllocate(size)
    memset(allocation, context.s8(0), size)
    return allocation.reinterpretAs(pointerTo(type))
}

/**
 * Whether this is an intrinsic function that needs an implementation from the backend. Assumes that none was found.
 */
internal val IrFunction.isIntrinsicWithoutImplementation: Boolean get() {
    return implementation == IrFunction.Implementation.INTRINSIC && !isAlwaysReplacedOnInvocation
}

private val intrinsicFunctions: Map<String, KotlinLlvmFunction<*, *>> by lazy {
    (
        listOf(
            arrayAddressOfFirst,
            cPointerAt,
            currentEnvironment,
            arraySize,
            arraySlice,
            arraySliceOrPanic,
            arrayTrimmed,
            weakToStrongOrNull,
            arrayAbstractFallibleGet,
            arrayAbstractFallibleSet,
            arrayAbstractPanicGet,
            arrayAbstractPanicSet,
            unwindContextSize,
            unwindCursorSize,
            unwindRegisterIp,
            openFlagDirectory,
            openFlagNoFollow,
            statSizeInWords,
            statMode,
            statLinkCount,
            syscallNumberGetdents64,
            locateExecutableThroughLoader,
            executablePathFromLoader,
            isNullBuiltin,
            addressOfBuiltin,
            panicOnThrowable,
            writeMemoryAddress,
            typeOfTypeArgument,
            reflectAnyTypeFunction,
            reflectionBaseTypeFunction,
            reflectionBaseTypeIsSameObjectAs,
            reflectionBaseTypeDynamicInstance,
            cellGetFunction,
            cellSetFunction,
            lazyGetFunction,
            arrayRuntimeTypeGetter,
            collectStackTrace,
            fillStackTraceOnThrow,
            identityCopy,
            stringCopy,
        )
            + intrinsicNumberOperations
    )
        .associateByErrorOnDuplicate { it.name }
}

private const val GLOBAL_INIT_STATE_UNINITIALIZED: Byte = 0
private const val GLOBAL_INIT_STATE_IN_PROGRESS: Byte = 1
private const val GLOBAL_INIT_STATE_INITIALIZED: Byte = 2
/** a circular initialization was detected and the program is about to exit */
private const val GLOBAL_INIT_STATE_FAILED: Byte = 3
