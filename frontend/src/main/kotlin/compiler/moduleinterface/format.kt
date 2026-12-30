package compiler.moduleinterface

import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstMutabilityTypeArgument
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.AstTypeArgument
import compiler.ast.type.AstUnionType
import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeReference
import java.nio.ByteBuffer
import java.nio.ByteOrder

/*
The format of module interface files. They are written and read from start to end, as sequences of these:

    u32     little-endian
    text    u32: number of bytes, UTF-8
    list    u32: number of elements, the elements

The file with the interface:

    u32     magic
    text    version of the compiler
    list of the strings: text
    list of the modules: string: name, list of strings: the modules it uses, u32: 1 if the module has a main function, 0 if not
    list of the types; a type mentions only types before it
    list of the source files: string: package, list each of the type aliases, base types, functions, global variables

Strings and types are mentioned by their index, 0 is none; so the first one has index 1.

The file with the locations, for diagnostics only:

    u32     magic
    text    version of the compiler
    list of the source files: text: path, text: package
    list of the locations: u32: index of the source file, u32 x4: line and column of the start and the end
    list of the names that are missing in the interface: text, see hiddenName

There is no version of the format, as the compiler accepts only files of its own version. ModuleInterfaceWriter is the
reference for the layout of the declarations.
*/
internal const val INTERFACE_MAGIC = 0x00494D45 // "EMI\0"
internal const val LOCATIONS_MAGIC = 0x534D4945 // "EIMS"

internal const val TYPE_KIND_ABSOLUTE = 1
internal const val TYPE_KIND_PARAMETER = 2
internal const val TYPE_KIND_INTERSECTION = 3
internal const val TYPE_KIND_UNION = 4

internal const val ARGUMENT_KIND_TYPE = 1
internal const val ARGUMENT_KIND_MUTABILITY = 2

internal const val VISIBILITY_DEFAULT = 0
internal const val VISIBILITY_PRIVATE = 1
internal const val VISIBILITY_MODULE = 2
internal const val VISIBILITY_PACKAGE = 3
internal const val VISIBILITY_EXPORT = 4

internal const val FUNCTION_FLAG_OPERATOR = 1 shl 0
internal const val FUNCTION_FLAG_INTRINSIC = 1 shl 1
internal const val FUNCTION_FLAG_NOTHROW = 1 shl 2
internal const val FUNCTION_FLAG_OVERRIDE = 1 shl 3
internal const val FUNCTION_FLAG_GETTER = 1 shl 4
internal const val FUNCTION_FLAG_SETTER = 1 shl 5
internal const val FUNCTION_FLAG_EXTERNAL = 1 shl 6
internal const val FUNCTION_FLAG_HAS_BODY = 1 shl 7

internal const val BASE_TYPE_FLAG_INTERFACE = 1 shl 0
internal const val BASE_TYPE_FLAG_ATOM = 1 shl 1
internal const val BASE_TYPE_FLAG_TOKEN = 1 shl 2
internal const val BASE_TYPE_FLAG_UNIQUE = 1 shl 3
internal const val BASE_TYPE_FLAG_ANNOTATABLE = 1 shl 4

internal const val MEMBER_FLAG_REASSIGNABLE = 1 shl 0
internal const val MEMBER_FLAG_INITIALIZED_BY_PARAMETER = 1 shl 1
internal const val MEMBER_FLAG_DECORATES = 1 shl 2
internal const val MEMBER_FLAG_REF = 1 shl 3

internal const val VARIABLE_FLAG_COMPILE_TIME_CONSTANT = 1 shl 0
internal const val VARIABLE_FLAG_NEEDS_CODE_TO_INITIALIZE = 1 shl 1

/** An enum constant as a number, 0 for `null` */
internal val Enum<*>?.code: Int get() = if (this == null) 0 else ordinal + 1
internal inline fun <reified E : Enum<E>> enumOfCode(code: Int): E? = if (code == 0) null else enumValues<E>()[code - 1]

/** Grows as needed */
internal class OutputBuffer {
    private var data = ByteBuffer.allocate(64 * 1024).order(ByteOrder.LITTLE_ENDIAN)

    fun u32(value: Int) {
        assureRemaining(4)
        data.putInt(value)
    }

    fun bytes(value: ByteArray) {
        assureRemaining(value.size)
        data.put(value)
    }

    fun text(value: String) {
        val utf8 = value.toByteArray(Charsets.UTF_8)
        u32(utf8.size)
        bytes(utf8)
    }

    inline fun <T> list(elements: Collection<T>, write: (T) -> Unit) {
        u32(elements.size)
        elements.forEach(write)
    }

    private fun assureRemaining(nBytes: Int) {
        if (data.remaining() >= nBytes) {
            return
        }
        data = ByteBuffer.allocate(maxOf(data.capacity() * 2, data.position() + nBytes))
            .order(ByteOrder.LITTLE_ENDIAN)
            .put(data.flip())
    }

    fun toByteArray(): ByteArray = data.array().copyOf(data.position())
}

/** The counterpart of [OutputBuffer] */
internal class InputBuffer(content: ByteArray) {
    private val data = ByteBuffer.wrap(content).order(ByteOrder.LITTLE_ENDIAN)

    fun u32(): Int {
        if (data.remaining() < 4) {
            throw InvalidModuleInterfaceException("the file is truncated")
        }
        return data.getInt()
    }

    fun text(): String {
        val utf8 = ByteArray(size())
        data.get(utf8)
        return String(utf8, Charsets.UTF_8)
    }

    inline fun <T> list(readElement: () -> T): List<T> {
        val size = size()
        return ArrayList<T>(size).also { list -> repeat(size) { list.add(readElement()) } }
    }

    /** All that has a size takes at least a byte per element. So this avoids allocating a lot for a corrupt file. */
    private fun size(): Int = u32().also {
        if (it !in 0..data.remaining()) {
            throw InvalidModuleInterfaceException("the file is corrupt or truncated")
        }
    }
}

/** Collects the strings and types, so that each is written only once */
internal class TablesWriter {
    private val stringIndices = LinkedHashMap<String, Int>()
    fun string(value: String?): Int = if (value == null) 0 else stringIndices.computeIfAbsent(value) { stringIndices.size + 1 }

    /** by what is written for the type, as the AST classes don't consider all of that in equals */
    private val typeIndices = LinkedHashMap<List<Int>, Int>()
    fun type(type: TypeReference?): Int {
        if (type == null) {
            return 0
        }

        val encoded = ArrayList<Int>()
        when (type) {
            is AstAbsoluteTypeReference -> {
                encoded.add(TYPE_KIND_ABSOLUTE)
                encoded.add(type.nullability.code)
                encoded.add(type.mutability.code)
                encoded.add(string(type.mutabilityParameter?.value))
                encoded.add(string(type.canonicalTypeName.packageName.toString()))
                encoded.add(string(type.canonicalTypeName.simpleName))
                encoded.add(if (type.arguments == null) 0 else 1)
                encoded.add(type.arguments?.size ?: 0)
                type.arguments?.forEach { encodeArgument(it, encoded) }
            }
            is NamedTypeReference -> {
                encoded.add(TYPE_KIND_PARAMETER)
                encoded.add(type.nullability.code)
                encoded.add(type.mutability.code)
                encoded.add(string(type.mutabilityParameter?.value))
                encoded.add(string(type.simpleName))
                encoded.add(type.limitedToMutability.code)
            }
            is AstIntersectionType -> {
                encoded.add(TYPE_KIND_INTERSECTION)
                encoded.add(type.components.size)
                type.components.forEach { encoded.add(type(it)) }
            }
            is AstUnionType -> {
                encoded.add(TYPE_KIND_UNION)
                encoded.add(type.components.size)
                type.components.forEach { encoded.add(type(it)) }
            }
        }

        // not computeIfAbsent: the components have been added to the map by now
        return typeIndices.getOrPut(encoded) { typeIndices.size + 1 }
    }

    private fun encodeArgument(argument: AstTypeArgument, into: MutableList<Int>) {
        when (argument) {
            is AstSpecificTypeArgument -> {
                into.add(ARGUMENT_KIND_TYPE)
                into.add(argument.variance.code)
                into.add(if (argument.isRef) 1 else 0)
                into.add(type(argument.type))
            }
            is AstMutabilityTypeArgument -> {
                into.add(ARGUMENT_KIND_MUTABILITY)
                into.add(argument.mutability.code)
                into.add(string(argument.mutabilityParameter?.value))
            }
            is AstWildcardTypeArgument -> error("see toSelfContainedAst")
        }
    }

    fun writeStrings(out: OutputBuffer) = out.list(stringIndices.keys, out::text)
    fun writeTypes(out: OutputBuffer) = out.list(typeIndices.keys) { encoded -> encoded.forEach(out::u32) }
}

class InvalidModuleInterfaceException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)
