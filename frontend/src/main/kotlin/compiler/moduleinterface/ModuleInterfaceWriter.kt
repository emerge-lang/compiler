package compiler.moduleinterface

import compiler.ast.AstFunctionAttribute
import compiler.ast.AstVisibility
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstIntersectionType
import compiler.ast.type.SlotOwnership
import compiler.ast.type.TypeReference
import compiler.binding.AccessorKind
import compiler.binding.BoundDeclaredFunction
import compiler.binding.BoundParameter
import compiler.binding.BoundTypeAlias
import compiler.binding.BoundVariable
import compiler.binding.BoundVisibility
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.basetype.BoundDeclaredBaseTypeMemberFunction
import compiler.binding.context.ModuleContext
import compiler.binding.context.SourceFile
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * Writes down everything that the compiler has to know about some modules to compile code that uses them. Requires that
 * the semantic analysis is complete and found no errors.
 *
 * The result depends only on what other modules can make use of: changing e.g. the body of a function or the place of a
 * declaration in its file doesn't change [interfaceFile].
 */
class ModuleInterfaceWriter private constructor(
    private val modules: List<ModuleContext>,
    private val compilerVersion: String,
    /**
     * If false, declarations that are not exported are left out. For the modules that come with the compiler this has to
     * be true: the backend makes use of declarations that are not accessible to emerge code.
     */
    private val includeAll: Boolean,
) {
    private val out = OutputBuffer()
    private val tables = TablesWriter()
    private val locations = ArrayList<Span>()

    private fun BoundVisibility.isVisibleOutside() = includeAll || this is BoundVisibility.ExportedScope
    private fun isHidden(type: BoundBaseType) = !type.visibility.isVisibleOutside() && type.context.moduleContext in modules

    private fun string(value: String?) = out.u32(tables.string(value))
    private fun type(type: BoundTypeReference?) = astType(type?.toSelfContainedAst(::isHidden))
    private fun astType(type: TypeReference?) = out.u32(tables.type(type))
    private fun flags(vararg flags: Pair<Int, Boolean>) = out.u32(flags.filter { it.second }.fold(0) { carry, (flag, _) -> carry or flag })

    /** The location itself is not part of the interface; it's the n-th one in the other file */
    private fun location(span: Span) {
        locations.add(span)
    }

    private fun writeInterface(): ByteArray {
        out.list(modules.flatMap { it.sourceFiles }.filter { it.hasAnythingVisibleOutside() }, ::sourceFile)
        val sourceFiles = out.toByteArray()

        // these are complete only now
        val file = OutputBuffer()
        val modulesAndUses = modules.map { module ->
            ModuleInInterface(
                tables.string(module.moduleName.toString()),
                module.explicitlyDependsOnModules.map { it.toString() }.sorted().map(tables::string),
                module.hasMainFunction(),
            )
        }
        file.u32(INTERFACE_MAGIC)
        file.text(compilerVersion)
        tables.writeStrings(file)
        file.list(modulesAndUses) { module ->
            file.u32(module.name)
            file.list(module.uses, file::u32)
            file.u32(if (module.hasMain) 1 else 0)
        }
        tables.writeTypes(file)
        file.bytes(sourceFiles)
        return file.toByteArray()
    }

    private class ModuleInInterface(val name: Int, val uses: List<Int>, val hasMain: Boolean)

    private fun SourceFile.hasAnythingVisibleOutside() = with(context) {
        (types + typeAliases + functions + variables).any { it.visibility.isVisibleOutside() }
    }

    private fun sourceFile(file: SourceFile) {
        string(file.context.packageName.toString())
        out.list(file.context.typeAliases.filter { it.visibility.isVisibleOutside() }, ::typeAlias)
        out.list(file.context.types.filter { it.visibility.isVisibleOutside() }, ::baseType)
        out.list(file.context.functions.filter { it.visibility.isVisibleOutside() }, ::function)
        out.list(file.context.variables.filter { it.visibility.isVisibleOutside() }) { globalVariable(it, file.context.packageName) }
    }

    private fun visibility(visibility: AstVisibility?) {
        out.u32(when (visibility) {
            null -> VISIBILITY_DEFAULT
            is AstVisibility.Private -> VISIBILITY_PRIVATE
            is AstVisibility.Module -> VISIBILITY_MODULE
            is AstVisibility.Package -> VISIBILITY_PACKAGE
            is AstVisibility.Export -> VISIBILITY_EXPORT
        })
        string((visibility as? AstVisibility.Package)?.packageName?.asCanonical?.toString())
    }

    private fun typeAlias(alias: BoundTypeAlias) {
        string(alias.simpleName)
        location(alias.declaration.declaredAt)
        visibility(alias.declaration.visibility)
        type(alias.resolvedType!!)
    }

    private fun typeParameters(parameters: List<BoundTypeParameter>) = out.list(parameters) { parameter ->
        string(parameter.name)
        out.u32(parameter.astNode.variance.code)
        out.u32(if (parameter.isMutabilityParameter) 1 else 0)
        type(parameter.bound.takeIf { parameter.astNode.bound != null })
    }

    private fun globalVariable(variable: BoundVariable, packageName: CanonicalElementName.Package) {
        string(variable.name)
        location(variable.declaration.declaredAt)
        visibility(variable.declaration.visibility)
        type(variable.typeAtDeclarationTime!!)
        flags(
            VARIABLE_FLAG_COMPILE_TIME_CONSTANT to variable.isInitializedToCompileTimeConstant,
            VARIABLE_FLAG_NEEDS_CODE_TO_INITIALIZE to variable.toBackendIrGlobal(packageName).needsCodeToInitialize,
        )
    }

    private fun functionAttributes(attributes: List<AstFunctionAttribute>, hasBody: Boolean) {
        val accessorKind = attributes.filterIsInstance<AstFunctionAttribute.Accessor>().firstOrNull()?.kind
        val external = attributes.filterIsInstance<AstFunctionAttribute.External>().firstOrNull()
        flags(
            FUNCTION_FLAG_OPERATOR to attributes.any { it is AstFunctionAttribute.Operator },
            FUNCTION_FLAG_INTRINSIC to attributes.any { it is AstFunctionAttribute.Intrinsic },
            FUNCTION_FLAG_NOTHROW to attributes.any { it is AstFunctionAttribute.Nothrow },
            FUNCTION_FLAG_OVERRIDE to attributes.any { it is AstFunctionAttribute.Override },
            FUNCTION_FLAG_GETTER to (accessorKind == AccessorKind.Read),
            FUNCTION_FLAG_SETTER to (accessorKind == AccessorKind.Write),
            FUNCTION_FLAG_EXTERNAL to (external != null),
            FUNCTION_FLAG_HAS_BODY to hasBody,
        )
        if (external != null) {
            string(external.ffiName.value)
            string(external.symbolName?.content?.content)
        }
        visibility(attributes.filterIsInstance<AstVisibility>().firstOrNull())
    }

    private fun function(function: BoundDeclaredFunction) {
        string(function.name)
        location(function.declaredAt)
        functionAttributes(function.attributes.attributes, hasBody = function.body != null)
        typeParameters(function.declaredTypeParameters)
        out.list(function.parameters.parameters, ::parameter)
        type(function.returnType!!)
    }

    private fun parameter(parameter: BoundParameter) {
        string(parameter.name)
        location(parameter.declaration.declaredAt)
        out.u32(parameter.declaration.ownership?.first.code)
        type(parameter.typeAtDeclarationTime!!)
    }

    private fun baseType(type: BoundBaseType) {
        string(type.simpleName)
        location(type.declaration.declaredAt)
        visibility(type.declaration.visibility)
        val annotationTargets = type.annotationTargets
        flags(
            BASE_TYPE_FLAG_INTERFACE to (type.kind == BoundBaseType.Kind.INTERFACE),
            BASE_TYPE_FLAG_ATOM to type.isAtom,
            BASE_TYPE_FLAG_TOKEN to (type.declaration.tokenKeyword != null),
            BASE_TYPE_FLAG_UNIQUE to type.isUnique,
            BASE_TYPE_FLAG_ANNOTATABLE to (annotationTargets != null),
        )
        out.list(annotationTargets?.map { it.toString() }?.sorted() ?: emptyList(), ::string)
        typeParameters(type.typeParameters ?: emptyList())

        val supertypes = type.superTypes.clauses.map { clause ->
            // whether a mutability is written matters: with none, functions for mutable receivers are inherited, too
            (clause.resolvedReference!!.toSelfContainedAst(::isHidden) as AstAbsoluteTypeReference).copy(mutability = clause.astNode.mutability)
        }
        astType(if (supertypes.size > 1) AstIntersectionType(supertypes, Span.UNKNOWN) else supertypes.singleOrNull())

        out.list(listOfNotNull(type.constructor)) { constructor ->
            location(constructor.declaredAt)
            functionAttributes(constructor.entryDeclaration.attributes, hasBody = true)
        }
        out.list(type.memberVariables, ::memberVariable)
        out.list(
            type.memberFunctions
                .flatMap { it.overloads }
                .filterIsInstance<BoundDeclaredBaseTypeMemberFunction>()
                .filter { it.ownerBaseType === type && isNeededOutside(it, type) },
            ::function,
        )
    }

    /**
     * Code in other modules can call a function through a supertype, or has to override it, even though it isn't exported.
     */
    private fun isNeededOutside(function: BoundDeclaredBaseTypeMemberFunction, type: BoundBaseType): Boolean {
        return function.visibility.isVisibleOutside()
            || type.kind == BoundBaseType.Kind.INTERFACE
            || function.attributes.firstOverrideAttribute != null
    }

    /**
     * Includes the ones that are not exported: they determine where the others are in memory, and are parameters of the
     * constructor.
     */
    private fun memberVariable(member: BoundBaseTypeMemberVariable) {
        string(member.name)
        location(member.declaredAt)
        visibility(member.entryDeclaration.variableDeclaration.visibility)
        type(member.type!!)
        flags(
            MEMBER_FLAG_REASSIGNABLE to member.isReAssignable,
            MEMBER_FLAG_INITIALIZED_BY_PARAMETER to member.isConstructorParameterInitialized,
            MEMBER_FLAG_DECORATES to member.isDecorated,
            MEMBER_FLAG_REF to (member.ownership == SlotOwnership.REF),
        )
    }

    private fun writeLocations(): ByteArray {
        val files = locations.map { it.sourceFile }.distinct()
        val indexByFile = files.withIndex().associate { (index, file) -> file to index }
        val out = OutputBuffer()
        out.u32(LOCATIONS_MAGIC)
        out.text(compilerVersion)
        out.list(files) {
            out.text(it.toString())
            out.text(it.packageName.toString())
        }
        out.list(locations) {
            out.u32(indexByFile.getValue(it.sourceFile))
            out.u32(it.fromLineNumber.toInt())
            out.u32(it.fromColumnNumber.toInt())
            out.u32(it.toLineNumber.toInt())
            out.u32(it.toColumnNumber.toInt())
        }
        out.list(hiddenNames().distinct().sorted(), out::text)
        return out.toByteArray()
    }

    /**
     * The declarations that are missing in the interface. They are not in the interface file, as that would then change
     * along with them.
     */
    private fun hiddenNames(): List<String> = modules.flatMap { it.sourceFiles }.flatMap { file ->
        val packageName = file.context.packageName
        val topLevel = with(file.context) {
            types.filterNot { it.visibility.isVisibleOutside() }.map { it.simpleName } +
                typeAliases.filterNot { it.visibility.isVisibleOutside() }.map { it.simpleName } +
                functions.filterNot { it.visibility.isVisibleOutside() }.map { it.name } +
                variables.filterNot { it.visibility.isVisibleOutside() }.map { it.name }
        }
        val members = file.context.types.filter { it.visibility.isVisibleOutside() }.flatMap { type ->
            type.memberFunctions
                .flatMap { it.overloads }
                .filterIsInstance<BoundDeclaredBaseTypeMemberFunction>()
                .filter { it.ownerBaseType === type && !isNeededOutside(it, type) }
                .map { hiddenName(type.canonicalName, it.name) }
        }
        topLevel.map { hiddenName(packageName, it) } + members
    }

    class Result(
        val interfaceFile: ByteArray,
        /** where the declarations are in the source code, and the names of the hidden ones; only needed for diagnostics */
        val locationsFile: ByteArray,
    )

    companion object {
        /** @param includeAll see [ModuleInterfaceWriter.includeAll] */
        fun write(modules: List<ModuleContext>, compilerVersion: String, includeAll: Boolean): Result {
            val writer = ModuleInterfaceWriter(modules, compilerVersion, includeAll)
            return Result(writer.writeInterface(), writer.writeLocations())
        }
    }
}
