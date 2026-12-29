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
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.AstMutabilityTypeArgument
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.AstSpecificTypeArgument
import compiler.ast.type.AstTypeArgument
import compiler.ast.type.AstUnionType
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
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
import java.nio.file.Path
import kotlin.io.path.readBytes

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

    /**
     * Whether the file with the locations made a difference up to now.
     */
    val isLocationsFileUsed: Boolean get() = locations.isUsed

    /** @param hasMainFunction whether the module has a `main` function, so it can start a program; see [EmergeBackend.link] */
    class Module(val name: CanonicalElementName.Package, val uses: Set<CanonicalElementName.Package>, val hasMainFunction: Boolean = false)

    companion object {
        /**
         * @param locationsFile is only read if a location is needed, for a diagnostic
         * @throws InvalidModuleInterfaceException if the file is not an interface file, or is from another version of
         * the compiler
         */
        fun read(interfaceFile: Path, locationsFile: Path, compilerVersion: String): ModuleInterface = read(interfaceFile) { data ->
            ModuleInterfaceReader(data, SourceLocations(locationsFile, compilerVersion), compilerVersion).read()
        }

        /**
         * Like [read], but only finds out which modules the interface is for.
         */
        fun readModules(interfaceFile: Path, compilerVersion: String): List<Module> = read(interfaceFile) { data ->
            ModuleInterfaceReader(data, SourceLocations(interfaceFile, compilerVersion), compilerVersion).readModules()
        }

        private fun <T> read(interfaceFile: Path, action: (InputBuffer) -> T): T {
            try {
                return action(InputBuffer(interfaceFile.readBytes()))
            } catch (ex: InvalidModuleInterfaceException) {
                throw InvalidModuleInterfaceException("$interfaceFile: ${ex.message}", ex)
            } catch (ex: IndexOutOfBoundsException) {
                throw InvalidModuleInterfaceException("$interfaceFile is corrupt", ex)
            }
        }
    }
}

private class ModuleInterfaceReader(
    private val data: InputBuffer,
    private val locations: SourceLocations,
    private val compilerVersion: String,
) {
    private var nLocations = 0
    private lateinit var strings: List<String>
    private val types = ArrayList<TypeReference>()
    private lateinit var lexerFile: InterfaceSourceFile

    private fun u32(): Int = data.u32()
    private inline fun <T> list(readElement: () -> T): List<T> = data.list(readElement)
    private inline fun <reified E : Enum<E>> enum(): E? = enumOfCode<E>(u32())
    private fun string(): String? = u32().let { if (it == 0) null else strings[it - 1] }
    private fun packageName() = CanonicalElementName.Package(string()!!.split('.'))
    private fun type(): TypeReference? = u32().let { if (it == 0) null else types[it - 1] }
    private fun location(): Span = lexerFile.spanOfLocation(nLocations++)

    private fun keyword(keyword: Keyword, span: Span) = KeywordToken(keyword, span = span)

    /** these come first, so that nothing else has to be read */
    fun readModules(): List<ModuleInterface.Module> {
        if (u32() != INTERFACE_MAGIC) {
            throw InvalidModuleInterfaceException("this is not a module interface file")
        }
        val actualVersion = data.text()
        if (actualVersion != compilerVersion) {
            throw InvalidModuleInterfaceException("written by version $actualVersion of the compiler, this is $compilerVersion; the module has to be compiled again")
        }

        strings = list(data::text)
        return list {
            val name = packageName()
            val uses = list(::packageName).toSet()
            when (val hasMain = u32()) {
                0 -> ModuleInterface.Module(name, uses, hasMainFunction = false)
                1 -> ModuleInterface.Module(name, uses, hasMainFunction = true)
                else -> throw InvalidModuleInterfaceException("invalid value for whether a module has a main function: $hasMain")
            }
        }
    }

    fun read(): ModuleInterface {
        val modules = readModules()
        val spanOfTypes = InterfaceSourceFile(modules.first().name, locations).spanOfUnknownLocation
        repeat(u32()) { types.add(typeDefinition(spanOfTypes)) }
        return ModuleInterface(modules, list(::sourceFile), locations)
    }

    private fun typeDefinition(span: Span): TypeReference = when (val kind = u32()) {
        TYPE_KIND_ABSOLUTE -> {
            val nullability = enum<TypeReference.Nullability>()!!
            val mutability = enum<TypeMutability>()
            val mutabilityParameter = identifier(span)
            val name = CanonicalElementName.BaseType(packageName(), string()!!)
            val hasArguments = u32() != 0
            val arguments = list { typeArgument(span) }
            AstAbsoluteTypeReference(name, arguments.takeIf { hasArguments }, nullability, mutability, span, mutabilityParameter)
        }
        TYPE_KIND_PARAMETER -> {
            val nullability = enum<TypeReference.Nullability>()!!
            val mutability = enum<TypeMutability>()
            val mutabilityParameter = identifier(span)
            NamedTypeReference(
                simpleName = string()!!,
                nullability = nullability,
                mutability = mutability,
                span = span,
                mutabilityParameter = mutabilityParameter,
                limitedToMutability = enum<TypeMutability>(),
            )
        }
        TYPE_KIND_INTERSECTION -> AstIntersectionType(list { type() as AstSimpleTypeReference }, span)
        TYPE_KIND_UNION -> AstUnionType(list { type()!! }, span)
        else -> throw InvalidModuleInterfaceException("unknown kind of type: $kind")
    }

    private fun typeArgument(span: Span): AstTypeArgument = when (val kind = u32()) {
        ARGUMENT_KIND_TYPE -> {
            val variance = enum<TypeVariance>()!!
            val isRef = u32() != 0
            AstSpecificTypeArgument(variance, type()!!, isRef = isRef)
        }
        ARGUMENT_KIND_MUTABILITY -> AstMutabilityTypeArgument(enum<TypeMutability>(), identifier(span), span)
        else -> throw InvalidModuleInterfaceException("unknown kind of type argument: $kind")
    }

    private fun identifier(span: Span): IdentifierToken? = string()?.let { IdentifierToken(it, span) }

    private fun sourceFile(): ASTSourceFile {
        lexerFile = InterfaceSourceFile(packageName(), locations)
        val file = ASTSourceFile(lexerFile)
        file.typeAliases.addAll(list(::typeAlias))
        file.baseTypes.addAll(list(::baseType))
        file.functions.addAll(list(::function))
        file.globalVariables.addAll(list(::globalVariable))
        return file
    }

    private fun visibility(span: Span): AstVisibility? {
        val kind = u32()
        val packageName = string()
        return when (kind) {
            VISIBILITY_DEFAULT -> null
            VISIBILITY_PRIVATE -> AstVisibility.Private(keyword(Keyword.PRIVATE, span))
            VISIBILITY_MODULE -> AstVisibility.Module(keyword(Keyword.MODULE, span))
            VISIBILITY_PACKAGE -> AstVisibility.Package(
                keyword(Keyword.PACKAGE, span),
                AstPackageName(packageName!!.split('.').map { IdentifierToken(it, span) }),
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
        val variance = enum<TypeVariance>()!!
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
        val ownership = enum<VariableOwnership>()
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
