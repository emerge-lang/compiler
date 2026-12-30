/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.binding.context

import compiler.diagnostic.Diagnostic
import compiler.diagnostic.MissingMainFunctionDiagnostic
import compiler.diagnostic.UnknownTypeDiagnostic
import compiler.moduleinterface.ModuleInterface
import compiler.moduleinterface.InvalidModuleInterfaceException
import compiler.InternalCompilerError
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.findExpansiveSupertypes
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.expansiveInheritance
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import textutils.capitalizeFirst
import kotlin.reflect.KProperty

/**
 * Bundles all modules that are part of a piece of software (e.g. an application), so it also
 * groups pre-defined modules like the core builtin types, dependencies and code that is specific
 * to the application/project currently being compiled.
 */
class SoftwareContext(
    /**
     * The module whose `main` function starts the program, if all of it is compiled at once. Then that module has to
     * have one, which [doSemanticAnalysis] reports. Null if the modules are compiled separately: any of them can have a
     * `main` function then, and which one counts is decided when linking.
     */
    val entrypointModule: CanonicalElementName.Package? = null,
) {
    private val modules: MutableList<ModuleContext> = ArrayList()

    /**
     * Creates and register a new [ModuleContext] in this software.
     * @return the new context so [SourceFile]s can be bound to it (see [ModuleContext.addSourceFile])
     */
    fun registerModule(
        name: CanonicalElementName.Package,
        dependsOnModules: Set<CanonicalElementName.Package>,
        isCompiledElsewhere: Boolean = false,
    ): ModuleContext {
        modules.find { it.moduleName.containsOrEquals(name) }?.let { conflictingModule ->
            throw IllegalArgumentException("Cannot add module $name to this ${this::class.simpleName}, because it already contains a module with conflicting name: $conflictingModule")
        }

        val moduleContext = ModuleContext(name, dependsOnModules, this, isCompiledElsewhere)
        modules.add(moduleContext)
        return moduleContext
    }

    fun getRegisteredModule(name: CanonicalElementName.Package): ModuleContext {
        return modules.find { it.moduleName == name } ?: throw IllegalStateException("Module $name has not been registered")
    }

    fun getModuleOfPackage(packageName: CanonicalElementName.Package): ModuleContext {
        return modules.find { it.moduleName.containsOrEquals(packageName) } ?: throw IllegalStateException("Package $packageName is not part of any registered module")
    }

    private val packages = HashMap<CanonicalElementName.Package, PackageContext>()

    /**
     * @return a reference to the requested package in this software context, or null if no module is known that
     * contains the package (see [registerModule]).
     */
    fun getPackage(name: CanonicalElementName.Package): PackageContext? {
        packages[name]?.let { return it }
        // there is no source file in the package, but the requested package may still be in the responsibility
        // of one of the known modules, so we should return an empty package context
        val emptyPackage = modules
            .find { it.moduleName.containsOrEquals(name) }
            ?.let { PackageContext(it, name) }
            ?: return null

        packages[name] = emptyPackage
        return emptyPackage
    }

    fun resolveBaseType(canonicalName: CanonicalElementName.BaseType): BoundBaseType? {
        return getPackage(canonicalName.packageName)?.resolveBaseType(canonicalName.simpleName)
    }

    private val moduleInterfaces = ArrayList<ModuleInterface>()

    /** see [ModuleInterface.isHidden] */
    fun isHiddenInCompiledModule(owner: CanonicalElementName, name: String) = moduleInterfaces.any { it.isHidden(owner, name) }

    /**
     * Registers the modules in the given [ModuleInterface] with all their declarations. To be used in place of [registerModule].
     */
    fun registerModules(moduleInterface: ModuleInterface) {
        moduleInterfaces.add(moduleInterface)
        val moduleContexts = moduleInterface.modules.map { registerModule(it.name, it.uses, isCompiledElsewhere = true) }
        for (sourceFile in moduleInterface.sourceFiles) {
            moduleContexts
                .single { it.moduleName.containsOrEquals(sourceFile.expectedPackageName) }
                .addSourceFile(sourceFile)
        }
    }

    /**
     * Has to be completed before the modules with source code are analysed.
     * @throws InvalidModuleInterfaceException if the interfaces don't fit together
     */
    private fun analyzeCompiledModules() {
        val compiledModules = modules.filter { it.isCompiledElsewhere }
        val compiledPackages = packages.values.filter { it.moduleContext.isCompiledElsewhere }
        val diagnosis = CompiledModulesDiagnosis()
        compiledModules.forEach { it.semanticAnalysisPhase1(diagnosis) }
        compiledPackages.forEach { it.semanticAnalysisPhase1(diagnosis) }
        compiledModules.forEach { it.semanticAnalysisPhase2(diagnosis) }
        compiledPackages.forEach { it.semanticAnalysisPhase2(diagnosis) }
        compiledModules.flatMap { it.sourceFiles }.flatMap { it.context.types }.forEach { it.semanticAnalysisPhase3(diagnosis) }

        diagnosis.unknownTypes.firstOrNull()?.let { finding ->
            throw InvalidModuleInterfaceException("The compiled modules don't fit together, some have to be compiled again: ${finding.message}")
        }
    }

    fun doSemanticAnalysis(diagnosis: Diagnosis) {
        analyzeCompiledModules()
        modules
            .asSequence()
            .flatMap { it.sourceFiles }
            .onEach {
                check(it.context.packageName in packages) {
                    "All packages explicitly mentioned in package declarations should have been registered until now"
                }
            }

        val modulesToAnalyze = modules.filterNot { it.isCompiledElsewhere }
        val packagesToAnalyze = packages.values.filterNot { it.moduleContext.isCompiledElsewhere }
        modulesToAnalyze.forEach { it.semanticAnalysisPhase1(diagnosis) }
        packagesToAnalyze.forEach { it.semanticAnalysisPhase1(diagnosis) }
        val baseTypes = packages.values.flatMap { it.types }
        findExpansiveSupertypes(baseTypes).forEach { supertype ->
            diagnosis.expansiveInheritance(baseTypes.first { supertype in it.superTypes.clauses }, supertype)
        }
        modulesToAnalyze.forEach { it.semanticAnalysisPhase2(diagnosis) }
        packagesToAnalyze.forEach { it.semanticAnalysisPhase2(diagnosis) }
        modulesToAnalyze.forEach { it.semanticAnalysisPhase3(diagnosis) }
        packagesToAnalyze.forEach { it.semanticAnalysisPhase3(diagnosis) }

        entrypointModule?.let { validateEntrypoint(diagnosis) }
    }

    /**
     * Asks for the main function of [entrypointModule]. The modules can have several, and in code that is compiled
     * separately, the one that counts is picked when linking; then this is not checked here.
     */
    private fun validateEntrypoint(diagnosis: Diagnosis) {
        val entrypoint = entrypointModule ?: return
        if (entrypointIsValidated) {
            return
        }
        entrypointIsValidated = true

        if (modules.firstOrNull { it.moduleName == entrypoint }?.hasMainFunction() != true) {
            diagnosis.add(MissingMainFunctionDiagnostic(entrypoint))
        }
    }

    private var entrypointIsValidated = false

    /**
     * @returns the IR representation of this software for the backend to process.
     * @throws InternalCompilerError if this software is not valid (semantic analysis not done, or it produced errors)
     */
    fun toBackendIr(): IrSoftwareContext {
        return IrSoftwareContextImpl(modules)
    }

    val emergeCorePackage: PackageContext by lazy {
        getPackage(EmergeConstants.CoreModule.NAME)
            ?: throw InternalCompilerError("Core package ${EmergeConstants.CoreModule.NAME} is not registered")
    }

    private fun lazyBaseTypeFromSource(name: CanonicalElementName.BaseType) = object {
        private lateinit var value: BoundBaseType
        operator fun getValue(thisRef: Any, p: KProperty<*>): BoundBaseType {
            if (!this::value.isInitialized) {
                value = resolveBaseType(name)
                    ?: throw InternalCompilerError("Did not find core type $name")
            }
            return value
        }
    }

    private fun coreType(name: String? = null) = object {
        private lateinit var value: BoundBaseType
        operator fun getValue(thisRef: Any, p: KProperty<*>): BoundBaseType {
            if (!this::value.isInitialized) {
                val simpleTypeName = name ?: p.name.capitalizeFirst()
                value = emergeCorePackage.resolveBaseType(simpleTypeName)
                    ?: throw InternalCompilerError("Did not find core type $simpleTypeName")
            }
            return value
        }
    }

    val any: BoundBaseType by coreType()
    val nonToken: BoundBaseType by coreType()
    val nothing: BoundBaseType by coreType()
    val unit: BoundBaseType by coreType()
    val bool: BoundBaseType by coreType()
    val s8: BoundBaseType by coreType()
    val u8: BoundBaseType by coreType()
    val s16: BoundBaseType by coreType()
    val u16: BoundBaseType by coreType()
    val s32: BoundBaseType by coreType()
    val u32: BoundBaseType by coreType()
    val s64: BoundBaseType by coreType()
    val u64: BoundBaseType by coreType()
    val sword: BoundBaseType by coreType("SWord")
    val uword: BoundBaseType by coreType("UWord")
    val string: BoundBaseType by coreType()
    val f32: BoundBaseType by coreType()
    val f64: BoundBaseType by coreType()
    val weak: BoundBaseType by coreType()
    val array: BoundBaseType by coreType()
    val throwable: BoundBaseType by lazyBaseTypeFromSource(EmergeConstants.CoreModule.THROWABLE_TYPE_NAME)
    val error: BoundBaseType by coreType()
    val annotatable: BoundBaseType by coreType()
    val reflectionBaseType: BoundBaseType by lazy {
        val reflectPackageName = CanonicalElementName.Package(listOf(
            "emerge", "core", "reflection"
        ))
        val reflectPackage = getPackage(reflectPackageName)
            ?: throw InternalCompilerError("reflect package not found!")

        reflectPackage.types
            .filter { it.simpleName == "ReflectionBaseType" }
            .singleOrNull()
            ?: throw InternalCompilerError("Could not find typeinfo type in emerge source")
    }
    val reflectionType: BoundBaseType by lazyBaseTypeFromSource(EmergeConstants.ReflectionModule.TYPE_TYPE_NAME)
    val reflectionNamedType: BoundBaseType by lazyBaseTypeFromSource(EmergeConstants.ReflectionModule.NAMED_TYPE_TYPE_NAME)
    val reflectionIntersectionType: BoundBaseType by lazyBaseTypeFromSource(EmergeConstants.ReflectionModule.INTERSECTION_TYPE_TYPE_NAME)
    val reflectionTypeArgument: BoundBaseType by lazyBaseTypeFromSource(EmergeConstants.ReflectionModule.TYPE_ARGUMENT_TYPE_NAME)

    val iterable by lazyBaseTypeFromSource(EmergeConstants.IterableContract.ITERABLE_TYPE_NAME)

    /**
     * @return the absolute bottom type, `Nothing`: it is const, so of any mutability it is a subtype of every type
     */
    fun getBottomType(span: Span) = nothing
        .getBoundReferenceAssertNoTypeParameters(span)
        .withMutability(TypeMutability.OWN)

    /**
     * @return the absolute top type (the type that is a supertype of all possible types), `read Any?`.
     */
    fun getTopType(span: Span) = any
        .getBoundReferenceAssertNoTypeParameters(span)
        .withMutability(TypeMutability.READONLY)
        .withCombinedNullability(TypeReference.Nullability.NULLABLE)
}

/**
 * There is no point in reporting anything on modules that have been compiled already. What can happen is that they were
 * compiled against different versions of each other.
 */
private class CompiledModulesDiagnosis : Diagnosis {
    val unknownTypes = ArrayList<Diagnostic>()
    override val nErrors get() = unknownTypes.size.toULong()
    override fun add(finding: Diagnostic) {
        if (finding is UnknownTypeDiagnostic) {
            unknownTypes.add(finding)
        }
    }

    // the declarations are also asked to do the analysis when code refers to them; they are done by then
    override fun hasSameDrainAs(other: Diagnosis) = true
}
