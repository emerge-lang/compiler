package compiler.moduleinterface

import compiler.ast.ASTSourceFile
import compiler.ast.AstAnnotationSet
import compiler.ast.AstCodeChunk
import compiler.ast.AstFunctionAttribute
import compiler.ast.AstPackageName
import compiler.ast.AstTypeAlias
import compiler.ast.AstVisibility
import compiler.ast.BaseTypeConstructorDeclaration
import compiler.ast.BaseTypeDeclaration
import compiler.ast.BaseTypeEntryDeclaration
import compiler.ast.BaseTypeMemberFunctionDeclaration
import compiler.ast.BaseTypeMemberVariableDeclaration
import compiler.ast.FunctionDeclaration
import compiler.ast.ParameterList
import compiler.ast.VariableDeclaration
import compiler.ast.VariableOwnership
import compiler.ast.expression.IdentifierExpression
import compiler.ast.expression.StringLiteralExpression
import compiler.ast.type.TypeParameter
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.AccessorKind
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import compiler.lexer.StringLiteralContentToken
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.channels.FileChannel
import java.nio.file.Path
import java.nio.file.StandardOpenOption

/**
 * What [ModuleInterfaceWriter] has written, as declarations whose code is missing. These can be bound like the ones from
 * source files, to a module that is marked as being compiled already.
 */
class ModuleInterface internal constructor(
    val modules: List<Module>,
    val sourceFiles: List<ASTSourceFile>,
    private val locations: SourceLocations,
) {
    /**
     * Whether something was left out of the interface because other modules cannot access it. Only to be used for
     * diagnostics, as it reads another file.
     * @param owner the package or base type that has the declaration with the given [name]
     */
    fun isHidden(owner: CanonicalElementName, name: String): Boolean = hiddenName(owner, name) in locations.hiddenNames

    class Module(val name: CanonicalElementName.Package, val uses: Set<CanonicalElementName.Package>)

    companion object {
        /**
         * @param locationsFile is only read if a location is needed, for a diagnostic
         * @throws InvalidModuleInterfaceException if the file is not an interface file, or is from another version of
         * the compiler
         */
        fun read(interfaceFile: Path, locationsFile: Path, compilerVersion: String): ModuleInterface {
            val data = FileChannel.open(interfaceFile, StandardOpenOption.READ).use {
                it.map(FileChannel.MapMode.READ_ONLY, 0, it.size())
            }
            try {
                return ModuleInterfaceReader(data, SourceLocations(locationsFile), compilerVersion).read()
            } catch (ex: InvalidModuleInterfaceException) {
                throw InvalidModuleInterfaceException("$interfaceFile: ${ex.message}", ex)
            } catch (ex: IndexOutOfBoundsException) {
                throw InvalidModuleInterfaceException("$interfaceFile is corrupt", ex)
            }
        }
    }
}

private class ModuleInterfaceReader(
    data: ByteBuffer,
    private val locations: SourceLocations,
    private val compilerVersion: String,
) {
    private val data: ByteBuffer = data.order(ByteOrder.LITTLE_ENDIAN)
    private var position = 0
    private var nLocations = 0
    private lateinit var tables: TablesReader
    private lateinit var lexerFile: InterfaceSourceFile

    private fun u32(): Int = data.getInt(position).also { position += 4 }
    private fun <T> list(readElement: () -> T): List<T> {
        val size = u32()
        return ArrayList<T>(size).also { list -> repeat(size) { list.add(readElement()) } }
    }
    private fun string(): String? = tables.string(u32())
    private fun type(): TypeReference? = tables.type(u32())
    private fun location(): Span = lexerFile.spanOfLocation(nLocations++)

    private fun keyword(keyword: Keyword, span: Span) = KeywordToken(keyword, span = span)

    fun read(): ModuleInterface {
        if (data.limit() < 3 * 4 || u32() != INTERFACE_MAGIC) {
            throw InvalidModuleInterfaceException("this is not a module interface file")
        }
        if (u32() != INTERFACE_FORMAT_VERSION) {
            throw InvalidModuleInterfaceException("written by another version of the compiler, the module has to be compiled again")
        }
        val compilerVersionString = u32()
        val stringsOffset = u32()
        val typesOffset = u32()
        val modulesOffset = u32()
        val sourceFilesOffset = u32()

        tables = TablesReader(data, stringsOffset, typesOffset, Span.UNKNOWN)
        val actualVersion = tables.string(compilerVersionString)
        if (actualVersion != compilerVersion) {
            throw InvalidModuleInterfaceException("written by version $actualVersion of the compiler, this is $compilerVersion; the module has to be compiled again")
        }

        position = modulesOffset
        val modules = list {
            ModuleInterface.Module(tables.packageName(u32()), list { tables.packageName(u32()) }.toSet())
        }
        // types mention no source location of their own
        tables = TablesReader(data, stringsOffset, typesOffset, InterfaceSourceFile(modules.first().name, locations).spanOfUnknownLocation)

        position = sourceFilesOffset
        return ModuleInterface(modules, list(::sourceFile), locations)
    }

    private fun sourceFile(): ASTSourceFile {
        lexerFile = InterfaceSourceFile(tables.packageName(u32()), locations)
        val file = ASTSourceFile(lexerFile)
        file.typeAliases.addAll(list(::typeAlias))
        file.baseTypes.addAll(list(::baseType))
        file.functions.addAll(list(::function))
        file.globalVariables.addAll(list(::globalVariable))
        return file
    }

    private fun visibility(span: Span): AstVisibility? {
        val kind = u32()
        val packageName = u32()
        return when (kind) {
            VISIBILITY_DEFAULT -> null
            VISIBILITY_PRIVATE -> AstVisibility.Private(keyword(Keyword.PRIVATE, span))
            VISIBILITY_MODULE -> AstVisibility.Module(keyword(Keyword.MODULE, span))
            VISIBILITY_PACKAGE -> AstVisibility.Package(
                keyword(Keyword.PACKAGE, span),
                AstPackageName(tables.packageName(packageName).components.map { IdentifierToken(it, span) }),
            )
            VISIBILITY_EXPORT -> AstVisibility.Export(keyword(Keyword.EXPORT, span))
            else -> throw InvalidModuleInterfaceException("unknown visibility: $kind")
        }
    }

    private fun typeAlias(): AstTypeAlias {
        val name = string()!!
        val span = location()
        return AstTypeAlias(visibility(span), keyword(Keyword.TYPEALIAS, span), IdentifierToken(name, span), type()!!)
    }

    private fun typeParameters(span: Span): List<TypeParameter> = list {
        val name = IdentifierToken(string()!!, span)
        val variance = enumOfCode<TypeVariance>(u32())!!
        val isMutabilityParameter = u32() != 0
        TypeParameter(variance, name, type(), span, isMutabilityParameter)
    }

    private fun globalVariable(): VariableDeclaration {
        val name = string()!!
        val span = location()
        val visibility = visibility(span)
        val type = type()!!
        val flags = u32()
        return VariableDeclaration(
            span,
            AstAnnotationSet.EMPTY,
            visibility,
            null,
            null,
            IdentifierToken(name, span),
            type,
            null,
            VariableDeclaration.CompiledInitializer(
                isCompileTimeConstant = flags and VARIABLE_FLAG_COMPILE_TIME_CONSTANT != 0,
                needsCode = flags and VARIABLE_FLAG_NEEDS_CODE_TO_INITIALIZE != 0,
            )
        )
    }

    /** @return second: whether there is a body */
    private fun functionAttributes(span: Span): Pair<List<AstFunctionAttribute>, Boolean> {
        val flags = u32()
        val attributes = ArrayList<AstFunctionAttribute>()
        fun ifSet(flag: Int, keyword: Keyword, attribute: (KeywordToken) -> AstFunctionAttribute) {
            if (flags and flag != 0) {
                attributes.add(attribute(keyword(keyword, span)))
            }
        }
        ifSet(FUNCTION_FLAG_OPERATOR, Keyword.OPERATOR, AstFunctionAttribute::Operator)
        ifSet(FUNCTION_FLAG_INTRINSIC, Keyword.INTRINSIC, AstFunctionAttribute::Intrinsic)
        ifSet(FUNCTION_FLAG_NOTHROW, Keyword.NOTHROW, AstFunctionAttribute::Nothrow)
        ifSet(FUNCTION_FLAG_OVERRIDE, Keyword.OVERRIDE, AstFunctionAttribute::Override)
        ifSet(FUNCTION_FLAG_GETTER, Keyword.GET) { AstFunctionAttribute.Accessor(AccessorKind.Read, it) }
        ifSet(FUNCTION_FLAG_SETTER, Keyword.SET) { AstFunctionAttribute.Accessor(AccessorKind.Write, it) }
        ifSet(FUNCTION_FLAG_EXTERNAL, Keyword.EXTERNAL) {
            val ffiName = IdentifierToken(string()!!, span)
            val delimiter = OperatorToken(Operator.STRING_DELIMITER, span)
            val symbolName = string()?.let { StringLiteralExpression(delimiter, StringLiteralContentToken(span, it), delimiter) }
            AstFunctionAttribute.External(it, ffiName, symbolName)
        }
        visibility(span)?.let(attributes::add)
        return Pair(attributes, flags and FUNCTION_FLAG_HAS_BODY != 0)
    }

    private fun function(): FunctionDeclaration {
        val name = string()!!
        val span = location()
        val (attributes, hasBody) = functionAttributes(span)
        val typeParameters = typeParameters(span)
        val parameters = list(::parameter)
        return FunctionDeclaration(
            AstAnnotationSet.EMPTY,
            keyword(Keyword.FUNCTION, span),
            attributes,
            IdentifierToken(name, span),
            typeParameters,
            ParameterList(parameters),
            type()!!,
            FunctionDeclaration.Body.CompiledElsewhere.takeIf { hasBody },
        )
    }

    private fun parameter(): VariableDeclaration {
        val name = string()!!
        val span = location()
        val ownership = enumOfCode<VariableOwnership>(u32())
        return VariableDeclaration(
            span,
            AstAnnotationSet.EMPTY,
            null,
            null,
            ownership?.let { Pair(it, keyword(it.keyword, span)) },
            IdentifierToken(name, span),
            type()!!,
            null,
        )
    }

    private fun baseType(): BaseTypeDeclaration {
        val name = string()!!
        val span = location()
        val visibility = visibility(span)
        val flags = u32()
        val annotationTargets = list {
            val canonicalName = string()!!
            CanonicalElementName.BaseType(
                CanonicalElementName.Package(canonicalName.substringBeforeLast('.').split('.')),
                canonicalName.substringAfterLast('.'),
            )
        }
        val typeParameters = typeParameters(span)
        val supertype = type()
        val entries = ArrayList<BaseTypeEntryDeclaration>()
        entries.addAll(list {
            val constructorSpan = location()
            BaseTypeConstructorDeclaration(
                AstAnnotationSet.EMPTY,
                functionAttributes(constructorSpan).first,
                keyword(Keyword.CONSTRUCTOR, constructorSpan),
                AstCodeChunk(emptyList(), constructorSpan),
            )
        })
        entries.addAll(list(::memberVariable))
        entries.addAll(list { BaseTypeMemberFunctionDeclaration(function()) })

        return BaseTypeDeclaration(
            AstAnnotationSet.EMPTY,
            keyword(Keyword.TOKEN, span).takeIf { flags and BASE_TYPE_FLAG_TOKEN != 0 },
            keyword(Keyword.UNIQUE, span).takeIf { flags and BASE_TYPE_FLAG_UNIQUE != 0 },
            keyword(
                when {
                    flags and BASE_TYPE_FLAG_ATOM != 0 -> Keyword.ATOM
                    flags and BASE_TYPE_FLAG_INTERFACE != 0 -> Keyword.INTERFACE_DEFINITION
                    else -> Keyword.CLASS_DEFINITION
                },
                span
            ),
            visibility,
            IdentifierToken(name, span),
            supertype,
            entries,
            typeParameters.takeUnless { it.isEmpty() },
            BaseTypeDeclaration.CompiledElsewhere(
                annotationTargets.toSet().takeIf { flags and BASE_TYPE_FLAG_ANNOTATABLE != 0 },
            ),
        )
    }

    private fun memberVariable(): BaseTypeMemberVariableDeclaration {
        val name = string()!!
        val span = location()
        val visibility = visibility(span)
        val type = type()!!
        val flags = u32()
        return BaseTypeMemberVariableDeclaration(
            AstAnnotationSet.EMPTY,
            listOfNotNull(
                keyword(Keyword.DECORATES, span).takeIf { flags and MEMBER_FLAG_DECORATES != 0 },
                keyword(Keyword.REF, span).takeIf { flags and MEMBER_FLAG_REF != 0 },
            ),
            VariableDeclaration(
                span,
                AstAnnotationSet.EMPTY,
                visibility,
                keyword(Keyword.VAR, span).takeIf { flags and MEMBER_FLAG_REASSIGNABLE != 0 },
                null,
                IdentifierToken(name, span),
                type,
                IdentifierExpression(IdentifierToken(EmergeConstants.MAGIC_IDENTIFIER_CONSTRUCTOR_INITIALIZED_MEMBER_VARIABLE, span))
                    .takeIf { flags and MEMBER_FLAG_INITIALIZED_BY_PARAMETER != 0 },
            )
        )
    }
}
