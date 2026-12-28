package compiler.moduleinterface

import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstMutabilityTypeArgument
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.AstTypeArgument
import compiler.ast.type.AstUnionType
import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.lexer.IdentifierToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.nio.ByteBuffer
import java.nio.ByteOrder

/*
The format of module interface files. All numbers are little-endian, all offsets count from the start of the file.

    header
        u32     magic
        u32     format version
        u32     string: version of the compiler
        u32 x4  offsets of the sections: strings, types, modules, source files
    strings
        u32     n
        u32 x n+1 offsets; string i is the UTF-8 in between offset i and i+1
    types
        u32     n
        u32 x n offsets of the types. A type mentions only types with a smaller index
    modules
        list of: string: name, list of strings: the modules it uses
    source files
        list of: string: package, list each of the type aliases, base types, functions, global variables

Strings and types are mentioned by their index, 0 is none; so the first one has index 1. A list is preceded by its
length (u32). ModuleInterfaceWriter is the reference for the layout of the declarations.
*/
internal const val INTERFACE_MAGIC = 0x00494D45 // "EMI\0"
internal const val LOCATIONS_MAGIC = 0x534D4945 // "EIMS"
internal const val INTERFACE_FORMAT_VERSION = 1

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
    val position: Int get() = data.position()

    fun u32(value: Int) {
        assureRemaining(4)
        data.putInt(value)
    }

    fun setU32(at: Int, value: Int) {
        data.putInt(at, value)
    }

    fun bytes(value: ByteArray) {
        assureRemaining(value.size)
        data.put(value)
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
                into.add(0)
            }
            is AstWildcardTypeArgument -> error("see toSelfContainedAst")
        }
    }

    fun writeTypes(out: OutputBuffer) {
        val offsetsAt = out.position + 4
        out.u32(typeIndices.size)
        repeat(typeIndices.size) { out.u32(0) }
        typeIndices.keys.forEachIndexed { index, encoded ->
            out.setU32(offsetsAt + index * 4, out.position)
            encoded.forEach(out::u32)
        }
    }

    fun writeStrings(out: OutputBuffer) {
        val offsetsAt = out.position + 4
        out.u32(stringIndices.size)
        repeat(stringIndices.size + 1) { out.u32(0) }
        stringIndices.keys.forEachIndexed { index, value ->
            out.setU32(offsetsAt + index * 4, out.position)
            out.bytes(value.toByteArray(Charsets.UTF_8))
        }
        out.setU32(offsetsAt + stringIndices.size * 4, out.position)
    }
}

/** Decodes strings and types on first use */
internal class TablesReader(
    private val data: ByteBuffer,
    private val stringsOffset: Int,
    private val typesOffset: Int,
    /** given to all the types */
    private val span: Span,
) {
    private val strings = arrayOfNulls<String>(data.getInt(stringsOffset))
    fun string(index: Int): String? {
        if (index == 0) {
            return null
        }

        strings[index - 1]?.let { return it }
        val offsetsAt = stringsOffset + 4 + (index - 1) * 4
        val start = data.getInt(offsetsAt)
        val bytes = ByteArray(data.getInt(offsetsAt + 4) - start)
        data.get(start, bytes)
        return String(bytes, Charsets.UTF_8).also { strings[index - 1] = it }
    }

    private val packages = HashMap<Int, CanonicalElementName.Package>()
    fun packageName(stringIndex: Int): CanonicalElementName.Package = packages.getOrPut(stringIndex) {
        CanonicalElementName.Package(string(stringIndex)!!.split('.'))
    }

    private val types = arrayOfNulls<TypeReference>(data.getInt(typesOffset))
    fun type(index: Int): TypeReference? {
        if (index == 0) {
            return null
        }

        types[index - 1]?.let { return it }
        return readType(data.getInt(typesOffset + 4 + (index - 1) * 4)).also { types[index - 1] = it }
    }

    private fun readType(offset: Int): TypeReference {
        fun int(index: Int) = data.getInt(offset + index * 4)
        return when (val kind = int(0)) {
            TYPE_KIND_ABSOLUTE -> AstAbsoluteTypeReference(
                CanonicalElementName.BaseType(packageName(int(4)), string(int(5))!!),
                if (int(6) == 0) null else List(int(7)) { index -> readArgument(offset + (8 + index * 4) * 4) },
                enumOfCode<TypeReference.Nullability>(int(1))!!,
                enumOfCode<TypeMutability>(int(2)),
                span,
                identifier(int(3)),
            )
            TYPE_KIND_PARAMETER -> NamedTypeReference(
                simpleName = string(int(4))!!,
                nullability = enumOfCode<TypeReference.Nullability>(int(1))!!,
                mutability = enumOfCode<TypeMutability>(int(2)),
                span = span,
                mutabilityParameter = identifier(int(3)),
                limitedToMutability = enumOfCode<TypeMutability>(int(5)),
            )
            TYPE_KIND_INTERSECTION -> AstIntersectionType(List(int(1)) { type(int(2 + it)) as AstSimpleTypeReference }, span)
            TYPE_KIND_UNION -> AstUnionType(List(int(1)) { type(int(2 + it))!! }, span)
            else -> throw InvalidModuleInterfaceException("unknown kind of type: $kind")
        }
    }

    private fun readArgument(offset: Int): AstTypeArgument {
        fun int(index: Int) = data.getInt(offset + index * 4)
        return when (val kind = int(0)) {
            ARGUMENT_KIND_TYPE -> AstSpecificTypeArgument(enumOfCode<TypeVariance>(int(1))!!, type(int(3))!!, isRef = int(2) != 0)
            ARGUMENT_KIND_MUTABILITY -> AstMutabilityTypeArgument(enumOfCode<TypeMutability>(int(1)), identifier(int(2)), span)
            else -> throw InvalidModuleInterfaceException("unknown kind of type argument: $kind")
        }
    }

    private fun identifier(stringIndex: Int): IdentifierToken? = string(stringIndex)?.let { IdentifierToken(it, span) }
}

class InvalidModuleInterfaceException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)
