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

package compiler.binding.basetype

import compiler.ast.AstAnnotationSet
import compiler.ast.AstCodeChunk
import compiler.ast.AtomCode
import compiler.ast.BaseTypeDeclaration
import compiler.ast.BaseTypeDestructorDeclaration
import compiler.ast.BaseTypeMemberFunctionDeclaration
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.TypeVariance
import compiler.binding.AccessorKind
import compiler.binding.AnnotationSubject
import compiler.binding.BoundAnnotationSet
import compiler.binding.BoundElement
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.BoundVisibility
import compiler.binding.DefinitionWithVisibility
import compiler.binding.SeanHelper
import compiler.binding.context.CTContext
import compiler.binding.type.BoundIntersectionTypeReference
import compiler.binding.type.BoundTypeArgument
import compiler.ast.type.TypeMutability
import compiler.binding.type.BoundTypeParameter
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.IrSimpleTypeImpl
import compiler.binding.type.PossibleRuntimeTypes
import compiler.binding.type.RootResolvedTypeReference
import compiler.binding.type.isAssignableTo
import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.MissingTokenModifierDiagnostic
import compiler.diagnostic.constTokenBaseType
import compiler.diagnostic.missingTokenModifier
import compiler.diagnostic.tokenInheritsNonToken
import compiler.diagnostic.UnconventionalTypeNameDiagnostic
import compiler.diagnostic.duplicateBaseTypeMembers
import compiler.diagnostic.entryNotAllowedOnBaseType
import compiler.diagnostic.getterAndSetterWithDifferentType
import compiler.diagnostic.memberFunctionImplementedOnInterface
import compiler.diagnostic.multipleAccessorsOnBaseType
import compiler.diagnostic.unconventionalTypeName
import compiler.diagnostic.unsupportedVarianceOnBaseTypeTypeParameter
import compiler.diagnostic.unusedMixin
import compiler.diagnostic.IllegalAtomDeclarationDiagnostic
import compiler.diagnostic.IllegalUniqueDeclarationDiagnostic
import compiler.diagnostic.virtualAndActualMemberVariableNameClash
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrInterface
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrOverloadGroup
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrTypeMutability
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import kotlinext.duplicatesBy
import java.util.Collections
import java.util.IdentityHashMap

class BoundBaseType(
    private val fileContext: CTContext,
    val typeRootContext: CTContext,
    val annotations: BoundAnnotationSet,
    val kind: Kind,
    override val visibility: BoundVisibility,
    val typeParameters: List<BoundTypeParameter>?,
    val superTypes: BoundSupertypeList,
    override val declaration: BaseTypeDeclaration,
    private val bindTimeDiagnosis: CollectingDiagnosis,
) : BoundElement<BaseTypeDeclaration>, DefinitionWithVisibility, AnnotationSubject {
    override val annotationTarget get() = when {
        isAtom -> EmergeConstants.CoreModule.Annotations.ATOM_TARGET
        kind == Kind.INTERFACE -> EmergeConstants.CoreModule.Annotations.INTERFACE_TARGET
        else -> EmergeConstants.CoreModule.Annotations.CLASS_TARGET
    }
    private val seanHelper = SeanHelper()

    /** see [SeanHelper.phase1InProgress] */
    val isPhase1InProgress: Boolean get() = seanHelper.phase1InProgress

    override val context: CTContext = fileContext
    val canonicalName: CanonicalElementName.BaseType by lazy {
        CanonicalElementName.BaseType(context.packageName, declaration.name.value)
    }
    val simpleName: String = declaration.name.value

    private lateinit var entries: List<BoundBaseTypeEntry<*>>
    lateinit var memberVariables: List<BoundBaseTypeMemberVariable>
        private set
    lateinit var declaredConstructors: Sequence<BoundClassConstructor>
        private set
    lateinit var declaredDestructors: Sequence<BoundClassDestructor>
        private set
    var constructor: BoundClassConstructor? = null
        private set

    /**
     * Late initialization so that references to this base-type can already be created in the entries
     * (member variables and constructor code).
     */
    fun init(constructor: BoundClassConstructor, memberVariables: List<BoundBaseTypeMemberVariable>, nonVariableEntries: List<BoundBaseTypeEntry<*>>) {
        this.constructor = constructor.takeIf { kind.hasCtorsAndDtors }
        this.memberVariables = memberVariables
        declaredDestructors = nonVariableEntries.filterIsInstance<BoundClassDestructor>().asSequence()

        this.entries = listOf(constructor) + memberVariables + nonVariableEntries
    }

    private fun buildBoundReference(arguments: List<BoundTypeArgument>?, span: Span): RootResolvedTypeReference {
        return RootResolvedTypeReference(
            this.context,
            AstAbsoluteTypeReference(canonicalName, span = span.deriveGenerated()),
            this,
            arguments,
        )
    }

    private val cachedReferenceNoneOrWildcardTypeArgumentsUnknownSpan by lazy {
        buildBoundReference(
            typeParameters?.let { parameters ->
                context.resolveTypeArguments(parameters.map { AstWildcardTypeArgument.INSTANCE }, parameters)
            },
            Span.UNKNOWN
        )
    }

    fun getBoundReferenceAssertNoTypeParameters(span: Span = Span.UNKNOWN): RootResolvedTypeReference {
        require(typeParameters.isNullOrEmpty())

        return if (span == Span.UNKNOWN) cachedReferenceNoneOrWildcardTypeArgumentsUnknownSpan else buildBoundReference(null, span)
    }

    fun getBoundReferenceWithNoneOrWildcardTypeArguments(span: Span = Span.UNKNOWN): RootResolvedTypeReference {
        return if (span == Span.UNKNOWN) {
            cachedReferenceNoneOrWildcardTypeArgumentsUnknownSpan
        } else {
            buildBoundReference(
                cachedReferenceNoneOrWildcardTypeArgumentsUnknownSpan.arguments,
                span,
            )
        }
    }

    /**
     * Always `null` if [Kind.hasCtorsAndDtors] is `false`. If `true`, is initialized in
     * [semanticAnalysisPhase1] to a given declaration or a generated one.
     */
    var destructor: BoundClassDestructor? by seanHelper.resultOfPhase1()
        private set

    private lateinit var allMemberFunctionOverloadSetsByName: Map<String, Collection<BoundOverloadSet<BoundMemberFunction>>>
    val memberFunctions: Collection<BoundOverloadSet<BoundMemberFunction>>
        get() {
            seanHelper.requirePhase1Done()
            if (!this::allMemberFunctionOverloadSetsByName.isInitialized) {
                return emptySet()
            }

            return allMemberFunctionOverloadSetsByName.values.flatten()
        }

    /** @return The member function overloads for the given name or an empty collection if no such member function is defined. */
    fun resolveMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> {
        seanHelper.requirePhase1Done()
        if (!this::allMemberFunctionOverloadSetsByName.isInitialized) {
            return emptySet()
        }

        return allMemberFunctionOverloadSetsByName.getOrDefault(name, emptySet())
            .filter { it.canonicalName.simpleName == name }
    }

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        return seanHelper.phase1(diagnosis) {
            bindTimeDiagnosis.replayOnto(diagnosis)

            annotations.semanticAnalysisPhase1(diagnosis)
            visibility.semanticAnalysisPhase1(diagnosis)

            typeParameters?.forEach {
                it.semanticAnalysisPhase1(diagnosis)
                if (it.astNode.variance != TypeVariance.UNSPECIFIED) {
                    diagnosis.unsupportedVarianceOnBaseTypeTypeParameter(it)
                }
            }
            superTypes.semanticAnalysisPhase1(diagnosis)
            sean1ValidateTokenModifier(diagnosis)

            entries.forEach {
                it.semanticAnalysisPhase1(diagnosis)
            }

            if (kind.hasCtorsAndDtors) {
                if (declaredDestructors.none()) {
                    val defaultDtorAst = BaseTypeDestructorDeclaration(
                        AstAnnotationSet.EMPTY,
                        KeywordToken(Keyword.DESTRUCTOR, span = declaration.declaredAt),
                        emptyList(),
                        AstCodeChunk(emptyList())
                    )
                    destructor = defaultDtorAst.bindTo(context, typeRootContext, typeParameters) { this }
                    destructor!!.semanticAnalysisPhase1(diagnosis)
                } else {
                    destructor = declaredDestructors.first()
                }
            } else {
                destructor = null
            }

            memberVariables.duplicatesBy(BoundBaseTypeMemberVariable::name).forEach { (_, dupMembers) ->
                diagnosis.duplicateBaseTypeMembers(this, dupMembers)
            }
            if (!kind.allowsMemberVariables) {
                memberVariables.forEach {
                    diagnosis.entryNotAllowedOnBaseType(this, it)
                }
            }

            if (!kind.allowMemberFunctionImplementations) {
                entries
                    .asSequence()
                    .filterIsInstance<BoundDeclaredBaseTypeMemberFunction>()
                    .filter { it.declaresReceiver }
                    .filter { it.body != null }
                    .forEach {
                        diagnosis.memberFunctionImplementedOnInterface(it)
                    }
            }

            lintSean1(diagnosis)

            val overriddenInheritedFunctions: MutableSet<BoundMemberFunction> = Collections.newSetFromMap(IdentityHashMap())
            val allMemberFunctions = mutableListOf<BoundMemberFunction>()
            entries.asSequence().filterIsInstance<BoundMemberFunction>().forEach {
                allMemberFunctions.add(it)
                it.overrides?.forEach(overriddenInheritedFunctions::add)
            }
            superTypes.inheritedMemberFunctions.asSequence()
                .filter { it !in overriddenInheritedFunctions }
                .map {
                    if (kind.memberFunctionsAbstractByDefault) it else PossiblyMixedInBoundMemberFunction(this, it)
                }
                .forEach(allMemberFunctions::add)

            allMemberFunctionOverloadSetsByName = allMemberFunctions
                .groupBy { Pair(it.name, it.parameters.parameters.size) }
                .map { (nameAndParamCount, overloads) ->
                    BoundOverloadSet(
                        CanonicalElementName.Function(
                            this@BoundBaseType.canonicalName,
                            nameAndParamCount.first,
                        ),
                        nameAndParamCount.second,
                        overloads,
                    )
                }
                .groupBy { it.canonicalName.simpleName }

            allMemberFunctionOverloadSetsByName.values.forEach { overloadSets ->
                overloadSets.forEach { overloadSet ->
                    overloadSet.semanticAnalysisPhase1(diagnosis)
                }
            }

            allMemberFunctions
                .asSequence()
                .filter { it.attributes.firstAccessorAttribute != null }
                .groupBy { it.name }
                .entries
                .map { (name, accessorFns) -> Pair(accessorFns, memberVariables.find { it.name == name }) }
                .filter { (_, memberVar) -> memberVar != null }
                .forEach { (accessorFns, memberVar) ->
                    diagnosis.virtualAndActualMemberVariableNameClash(
                        memberVar!!.entryDeclaration,
                        accessorFns,
                    )
                }
        }
    }

    fun resolveMemberVariable(name: String): BoundBaseTypeMemberVariable? = memberVariables.find { it.name == name }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        return seanHelper.phase2(diagnosis) {
            annotations.semanticAnalysisPhase2(diagnosis)

            entries.forEach { it.semanticAnalysisPhase2(diagnosis) }

            typeParameters?.forEach { it.semanticAnalysisPhase2(diagnosis) }
            superTypes.semanticAnalysisPhase2(diagnosis)
            entries.forEach { it.semanticAnalysisPhase2(diagnosis) }
            destructor?.semanticAnalysisPhase2(diagnosis)

            allMemberFunctionOverloadSetsByName.values.forEach { overloadSets ->
                overloadSets.forEach { overloadSet ->
                    overloadSet.semanticAnalysisPhase2(diagnosis)
                }
            }

            allMemberFunctionOverloadSetsByName.forEach { memberFnName, overloadSets ->
                val byKind = overloadSets.asSequence()
                    .flatMap { it.overloads }
                    .filter { it.attributes.firstAccessorAttribute != null }
                    .groupBy { it.attributes.firstAccessorAttribute!!.kind }

                byKind
                    .filter { (kind, _ ) ->
                        // getters need not be checked: by necessity of their contract, they will form an overload set,
                        // and if there is more than one fn in that set, it is an ambiguity that is reported elsewhere
                        kind in setOf(AccessorKind.Write)
                    }
                    .filter { (_, accessors) -> accessors.size > 1 }
                    .forEach { (kind, accessors) ->
                        diagnosis.multipleAccessorsOnBaseType(memberFnName, kind, accessors)
                    }

                val getter = byKind[AccessorKind.Read]?.firstOrNull()
                val getterType = getter?.let(AccessorKind.Read::extractMemberType)
                val setter = byKind[AccessorKind.Write]?.firstOrNull()
                val setterType = setter?.let(AccessorKind.Write::extractMemberType)
                if (getterType != null && setterType != null && getterType != setterType) {
                    diagnosis.getterAndSetterWithDifferentType(memberFnName, getter, setter)
                }
            }
        }
    }

    /** Whether this type is in a module that is compiled already. There is no code in it then. */
    val isCompiledElsewhere: Boolean get() = declaration.compiledElsewhere != null

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        if (isCompiledElsewhere) {
            // this phase is about the code
            return seanHelper.phase3(diagnosis) {}
        }

        return seanHelper.phase3(diagnosis, runIfErrorsPreviously = false) {
            annotations.semanticAnalysisPhase3(diagnosis)

            if (!kind.memberFunctionsAbstractByDefault) {
                val memberFunctionsNeedingMixin = allMemberFunctionOverloadSetsByName.values
                    .flatten()
                    .flatMap { it.overloads }
                    .filterIsInstance<PossiblyMixedInBoundMemberFunction>()

                val mixins = constructor?.mixins ?: emptySet()
                for (fnNeedingMixin in memberFunctionsNeedingMixin) {
                    var originallyInheritedFrom = fnNeedingMixin.declaredOnType
                    var pivot: InheritedBoundMemberFunction? = fnNeedingMixin.inheritedFn
                    while (pivot != null) {
                        originallyInheritedFrom = pivot.declaredOnType
                        pivot = pivot.supertypeMemberFn as? InheritedBoundMemberFunction
                    }

                    mixins
                        .firstOrNull { mixin ->
                            val type = mixin.type ?: return@firstOrNull false
                            type.isAssignableTo(originallyInheritedFrom.getBoundReferenceWithNoneOrWildcardTypeArguments())
                        }
                        ?.assignToFunction(fnNeedingMixin)
                }
            } else {
                // if there are constructors, there could be mixins. But in this branch, they're not considered
                // if that is the case, there's a fundamental bug and the chances for miscompilation are huge
                check(!kind.hasCtorsAndDtors)
                check(constructor == null)
            }
            typeParameters?.forEach { it.semanticAnalysisPhase3(diagnosis) }
            superTypes.semanticAnalysisPhase3(diagnosis)
            entries.forEach { it.semanticAnalysisPhase3(diagnosis) }
            constructor?.semanticAnalysisPhase3(diagnosis)
            destructor?.semanticAnalysisPhase3(diagnosis)

            allMemberFunctionOverloadSetsByName.values
                .flatten()
                .flatMap { it.overloads }
                .forEach { it.semanticAnalysisPhase3(diagnosis) }

            constructor?.mixins
                ?.filter { !it.used }
                ?.forEach(diagnosis::unusedMixin)
        }
    }

    override fun validateAccessFrom(location: Span, diagnosis: Diagnosis) {
        visibility.validateAccessFrom(location, this, diagnosis)
    }

    override fun toStringForErrorMessage() = "class $simpleName"

    private fun lintSean1(diagnosis: Diagnosis) {
        if (declaration.name.value.any { it == '_' }) {
            diagnosis.unconventionalTypeName(declaration.name, UnconventionalTypeNameDiagnostic.ViolatedConvention.UPPER_CAMEL_CASE)
        } else if (!declaration.name.value.first().isUpperCase()) {
            diagnosis.unconventionalTypeName(declaration.name, UnconventionalTypeNameDiagnostic.ViolatedConvention.FIRST_LETTER_UPPERCASE)
        }
    }

    private val _fields: MutableList<BaseTypeField> = ArrayList()
    val fields: List<BaseTypeField> = _fields

    /**
     * allocate a field of type [type] in instances of this [BoundBaseType].
     *
     * **must be called before semantic analysis is done, latest before generating IR.**
     */
    fun allocateField(type: BoundTypeReference): BaseTypeField {
        seanHelper.requirePhase3Done()

        val field = BaseTypeField(_fields.size, type)
        _fields.add(field)

        return field
    }

    /**
     * For classes: the fields holding the runtime type information for each type parameter,
     * see [IrClass.typeParameterFields]. Allocated when the backend IR is first requested.
     */
    val typeParameterFields: Map<BoundTypeParameter, BaseTypeField> by lazy {
        if (kind != Kind.CLASS) {
            return@lazy emptyMap()
        }
        val fieldType = context.swCtx.reflectionType
            .getBoundReferenceAssertNoTypeParameters()
            .withMutability(TypeMutability.IMMUTABLE)
        (typeParameters ?: emptyList()).associateWith { allocateField(fieldType) }
    }

    /**
     * Allocates the fields for the member variables and the type parameters. These have to come before all others, so
     * that code in other modules knows where they are without having to know about the others (e.g. of mixins).
     */
    private fun assureDeclaredFieldsAllocated() {
        memberVariables.forEach {
            it.assureFieldAllocated()
        }
        typeParameterFields
    }

    /** Allocates a field that only the code of this very type accesses, e.g. to hold a mixin. */
    fun allocateInternalField(type: BoundTypeReference): BaseTypeField {
        assureDeclaredFieldsAllocated()
        return allocateField(type)
    }

    private val backendIr by lazy {
        assureDeclaredFieldsAllocated()
        kind.toBackendIr(this)
    }
    fun toBackendIr(): IrBaseType = backendIr

    val irReadNotNullReference: IrType by lazy {
        IrSimpleTypeImpl(backendIr, IrTypeMutability.READONLY, false)
    }

    override fun toString() = "${kind.name.lowercase()} $canonicalName"

    /**
     * True iff this is one of the core numeric types of the language:
     * * all the numeric types, ints and floats
     */
    val isCoreNumericType: Boolean
        get() = this in setOf(
            context.swCtx.s8,
            context.swCtx.u8,
            context.swCtx.s16,
            context.swCtx.u16,
            context.swCtx.s32,
            context.swCtx.u32,
            context.swCtx.s64,
            context.swCtx.u64,
            context.swCtx.sword,
            context.swCtx.uword,
            context.swCtx.f32,
            context.swCtx.f64,
        )

    /**
     * True iff this is one of the core integer types of the language, the [isCoreNumericType]s except the floats.
     */
    val isCoreIntegerType: Boolean
        get() = isCoreNumericType && this != context.swCtx.f32 && this != context.swCtx.f64

    /**
     * True iff this is one of the core scalar types of the language:
     * * all the numeric types, ints and floats
     * * bool
     */
    val isCoreScalar: Boolean
        get() = isCoreNumericType || this in setOf(
            context.swCtx.bool,
        )

    /**
     * Whether this type or one it inherits from is declared `const` on a supertype (`class Foo : const Any`): all
     * references to it are immutable.
     */
    val isConst: Boolean get() = superTypes.isConst || isAtom

    /**
     * Whether this is an `atom`: a stateless class with exactly one, static instance, shared by all threads. Its
     * name evaluates to that instance.
     */
    val isAtom: Boolean get() = declaration.isAtom

    /**
     * If this type is an annotation class: what its annotations can be written on, see
     * [compiler.binding.AnnotationSubject.annotationTarget]. `null` if this type doesn't have a valid `Annotatable`
     * annotation. Available after phase 2.
     */
    val annotationTargets: Set<CanonicalElementName.BaseType>? get() = declaration.compiledElsewhere?.annotationTargets ?: annotations.annotationTargets

    /** Whether there is an `Annotatable` annotation on this type, be it valid or not. Available after phase 2. */
    val isDeclaredAnnotatable: Boolean get() = declaration.compiledElsewhere?.annotationTargets != null
        || annotations.anyOfType(EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME)

    /**
     * Whether the instances of this type are tokens: it is declared `token`, or a subtype of a type that is (which
     * has to be declared `token` as well, see [sean1ValidateTokenModifier]; it counts as one either way, so that a
     * missing modifier doesn't open a hole in the rules).
     *
     * A base type that is neither this nor [isNonToken] says nothing about its instances; only interfaces do
     * that. See [BoundTypeReference.mayBeToken] for what that means for a type.
     */
    val isToken: Boolean get() = declaration.tokenKeyword != null || declaration.uniqueKeyword != null || superTypes.inheritsToken

    /**
     * Whether this is a `unique class`: a token class of which there is at most one instance per process. The
     * instance is obtained with the function `take` that the compiler adds, see [compiler.ast.UniqueClassCode].
     */
    val isUnique: Boolean get() = declaration.uniqueKeyword != null

    /**
     * Whether this type says in writing that its instances are no tokens: it is `NonToken`, inherits from it,
     * or [isConst], as a token is never const.
     */
    val isDeclaredNonToken: Boolean get() = this === context.swCtx.nonToken || isConst || superTypes.inheritsNonToken

    /**
     * Whether the instances of this type are no tokens: [isDeclaredNonToken], or a class that is not [isToken].
     * Such a type is a subtype of `NonToken`.
     */
    val isNonToken: Boolean get() = !isToken && (kind == Kind.CLASS || isDeclaredNonToken)

    /**
     * @return the type a member variable of this type has, when [declaredType] is what its declaration says. In a
     * class that is no token class, a type that may be a token is narrowed to `NonToken`. Not so for the type
     * parameters of this class: what they are bound to decides, see [BoundTypeReference.mayBeToken].
     */
    fun narrowMemberVariableType(declaredType: BoundTypeReference): BoundTypeReference {
        if (isToken || !declaredType.mayBeTokenUnless(typeParameters ?: emptyList())) {
            return declaredType
        }

        return with(BoundIntersectionTypeReference) { declaredType.asNoToken() }
    }

    private fun sean1ValidateTokenModifier(diagnosis: Diagnosis) {
        if (isAtom) {
            sean1ValidateAtom(diagnosis)
            return
        }

        if (isUnique) {
            if (kind != Kind.CLASS) {
                diagnosis.add(IllegalUniqueDeclarationDiagnostic(
                    "Only classes can be unique; $simpleName is an interface",
                    declaration.uniqueKeyword!!.span,
                ))
            } else if (!typeParameters.isNullOrEmpty()) {
                diagnosis.add(IllegalUniqueDeclarationDiagnostic(
                    "A unique class cannot have type parameters: there is one instance of $simpleName, not one per type argument",
                    typeParameters.first().astNode.span,
                ))
            }
        }

        if (declaration.tokenKeyword == null && !isUnique) {
            superTypes.clauses
                .firstOrNull { it.resolvedReference?.baseType?.isToken == true }
                ?.let { tokenSupertype ->
                    diagnosis.missingTokenModifier(this, MissingTokenModifierDiagnostic.Reason.Supertype(tokenSupertype.resolvedReference!!.baseType))
                }
        }

        if (isToken && isConst) {
            diagnosis.constTokenBaseType(this)
        } else if (isToken && isDeclaredNonToken) {
            diagnosis.tokenInheritsNonToken(this)
        }
    }

    private fun sean1ValidateAtom(diagnosis: Diagnosis) {
        (declaration.tokenKeyword ?: declaration.uniqueKeyword)?.let { keyword ->
            diagnosis.add(IllegalAtomDeclarationDiagnostic(
                "An atom cannot be a token: $simpleName would be mutable state reachable from anywhere",
                keyword.span,
            ))
        }
        superTypes.clauses
            .firstOrNull { it.resolvedReference?.baseType?.isToken == true }
            ?.let { tokenSupertype ->
                diagnosis.add(IllegalAtomDeclarationDiagnostic(
                    "An atom cannot be a token: $simpleName would be mutable state reachable from anywhere",
                    tokenSupertype.astNode.span ?: declaration.declaredAt,
                ))
            }
        if (!typeParameters.isNullOrEmpty()) {
            diagnosis.add(IllegalAtomDeclarationDiagnostic(
                "An atom cannot have type parameters: there is exactly one instance of every atom",
                typeParameters.first().astNode.span,
            ))
        }
        declaration.entryDeclarations
            .filterIsInstance<BaseTypeMemberFunctionDeclaration>()
            .filter { it.name.value == AtomCode.EQUALS_FUNCTION_NAME }
            .forEach { equalsDeclaration ->
                diagnosis.add(IllegalAtomDeclarationDiagnostic(
                    "An atom cannot declare ${AtomCode.EQUALS_FUNCTION_NAME}: atoms are compared by identity, the compiler adds ${AtomCode.EQUALS_FUNCTION_NAME} to every atom",
                    equalsDeclaration.name.span,
                ))
            }
    }

    /** @return Whether this type is the same as or a subtype of the given type. */
    infix fun isSubtypeOf(supertype: BoundBaseType): Boolean {
        if (supertype === this) return true
        if (supertype === context.swCtx.any) return true
        if (supertype === context.swCtx.nothing) return false
        if (this === context.swCtx.nothing) return true
        if (supertype === context.swCtx.nonToken) return isNonToken

        return supertype in this.superTypes.preprocessedInheritanceTree.parameterizedSupertypes.keys
    }

    /**
     * The most specific base types that both `this` and [other] are subtypes of: those of their common supertypes
     * that no other common supertype is a subtype of. There can be more than one, e.g. for two classes that both
     * implement the unrelated interfaces `I` and `J`; then their values have both `I` and `J` in common. `Any` if
     * they have nothing else in common.
     *
     * Ordered by canonical name, so that the result doesn't depend on the order of `this` and [other].
     * Like [isSubtypeOf], only valid once the supertypes of both are known (semantic analysis phase 1).
     */
    fun minimalCommonSupertypesWith(other: BoundBaseType): List<BoundBaseType> {
        if (this === context.swCtx.nothing) return listOf(other)
        if (other === context.swCtx.nothing) return listOf(this)
        if (this isSubtypeOf other) return listOf(other)
        if (other isSubtypeOf this) return listOf(this)

        val common = superTypes.preprocessedInheritanceTree.parameterizedSupertypes.keys
            .filter { other isSubtypeOf it }
        return common
            .filter { candidate -> common.none { it !== candidate && it isSubtypeOf candidate } }
            .sortedBy { it.canonicalName.toString() }
            .ifEmpty { listOf(context.swCtx.any) }
    }

    /**
     * The classes that values of this type can be at runtime, see [BoundTypeReference.possibleRuntimeTypes].
     * Only valid from semantic analysis phase 2 on, when the supertypes of all base types are known.
     */
    val possibleRuntimeTypes: PossibleRuntimeTypes by lazy {
        if (!kind.allowsSubtypes) {
            return@lazy PossibleRuntimeTypes.Closed(setOf(this), includesNull = false)
        }

        // a subtype cannot be more visible than its supertype (see RootResolvedTypeReference.validate), so all
        // subtypes are declared within the boundary of this types visibility
        val candidates = visibility.baseTypesWithinBoundary
            ?: return@lazy PossibleRuntimeTypes.Open("`$canonicalName` is $visibility, so code in other modules can declare subtypes of it")

        PossibleRuntimeTypes.Closed(
            candidates
                .filter { !it.kind.allowsSubtypes && it isSubtypeOf this }
                .toCollection(LinkedHashSet()),
            includesNull = false,
        )
    }

    enum class Kind(
        val namePlural: String,
        val hasCtorsAndDtors: Boolean,
        val allowsMemberVariables: Boolean,
        val allowMemberFunctionImplementations: Boolean,
        val allowsSubtypes: Boolean,
    ) {
        CLASS(
            "classes",
            hasCtorsAndDtors = true,
            allowsMemberVariables = true,
            allowMemberFunctionImplementations = true,
            allowsSubtypes = false,
        ),
        INTERFACE(
            "interfaces",
            hasCtorsAndDtors = false,
            allowsMemberVariables = false,
            allowMemberFunctionImplementations = false,
            allowsSubtypes = true,
        ),
        ;

        val memberFunctionsAbstractByDefault: Boolean = !allowMemberFunctionImplementations

        fun toBackendIr(typeDef: BoundBaseType): IrBaseType = when(this) {
            CLASS -> IrClassImpl(typeDef)
            INTERFACE -> IrInterfaceImpl(typeDef)
        }

        override fun toString() = name.lowercase()
    }

    companion object {
        /**
         * Suppose
         *
         *     class A
         *     class AB : A
         *     class ABC : AB
         *     class C
         *
         * then these are the closest common ancestors:
         *
         * | Types       | Closes common ancestor |
         * | ----------- | ---------------------- |
         * | A, AB       | A                      |
         * | AB, ABC     | AB                     |
         * | A, ABC      | A                      |
         * | C, A        | Any                    |
         * | AB, C       | Any                    |
         *
         * @return the most specific type that all the given types can be assigned to
         */
        fun closestCommonSupertypeOf(types: List<BoundBaseType>): BoundBaseType {
            if (types.isEmpty()) throw IllegalArgumentException("At least one type must be provided")

            val typesExcludingNothing = types.filter { it !== it.context.swCtx.nothing }
            if (typesExcludingNothing.isEmpty()) {
                return types.first() // is definitely the nothing type, just checked
            }
            if (typesExcludingNothing.size == 1) {
                return typesExcludingNothing[0]
            }

            // every common supertype of all the types is a supertype of one of the minimal common supertypes of the
            // ones before, so it suffices to carry those on
            var minimal: List<BoundBaseType> = listOf(typesExcludingNothing.first())
            for (type in typesExcludingNothing.drop(1)) {
                val candidates = minimal.flatMap { it.minimalCommonSupertypesWith(type) }.distinct()
                minimal = candidates.filter { candidate -> candidates.none { it !== candidate && it isSubtypeOf candidate } }
            }

            return minimal.singleOrNull() ?: typesExcludingNothing.first().context.swCtx.any
        }

        /**
         * @see [closestCommonSupertypeOf]
         */
        fun closestCommonSupertypeOf(vararg types: BoundBaseType): BoundBaseType {
            return closestCommonSupertypeOf(types.asList())
        }
    }
}

private fun BoundBaseType.parameterizedSupertypesBackendIr(): Map<IrInterface, IrParameterizedType> {
    return superTypes.preprocessedInheritanceTree.parameterizedSupertypes
        .mapNotNull { (superBaseType, supertype) ->
            val irSupertype = supertype.toBackendIr() as? IrParameterizedType ?: return@mapNotNull null
            (superBaseType.toBackendIr() as IrInterface) to irSupertype
        }
        .toMap()
}

private class IrInterfaceImpl(
    val typeDef: BoundBaseType,
) : IrInterface {
    override val canonicalName: CanonicalElementName.BaseType = typeDef.canonicalName
    override val supertypes: Set<IrInterface> get() = typeDef.superTypes.directSuperBaseTypes.map { it.toBackendIr() as IrInterface }.toSet()
    override val parameterizedSupertypes by lazy { typeDef.parameterizedSupertypesBackendIr() }
    override val isConst: Boolean get() = typeDef.isConst
    override val isNonToken: Boolean get() = typeDef.isNonToken
    override val parameters = typeDef.typeParameters?.map { it.toBackendIr() } ?: emptyList()
    override val memberFunctions by lazy { typeDef.memberFunctions.map { it.toBackendIr() as IrOverloadGroup<IrMemberFunction> } }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is IrInterfaceImpl) return false

        if (canonicalName != other.canonicalName) return false

        return true
    }

    override fun hashCode(): Int {
        return canonicalName.hashCode()
    }

    override fun toString() = "IrInterface[$canonicalName]"
}

private class IrClassImpl(
    val typeDef: BoundBaseType,
) : IrClass {
    override val canonicalName: CanonicalElementName.BaseType = typeDef.canonicalName
    override val supertypes: Set<IrInterface> get() = typeDef.superTypes.directSuperBaseTypes.map { it.toBackendIr() as IrInterface }.toSet()
    override val parameterizedSupertypes by lazy { typeDef.parameterizedSupertypesBackendIr() }
    override val isConst: Boolean get() = typeDef.isConst
    override val isNonToken: Boolean get() = typeDef.isNonToken
    override val parameters = typeDef.typeParameters?.map { it.toBackendIr() } ?: emptyList()
    override val fields by lazy { typeDef.fields.map { it.toBackendIr() } }
    override val typeParameterFields by lazy {
        typeDef.typeParameterFields.entries.associate { (parameter, field) -> parameter.toBackendIr() to field.toBackendIr() }
    }
    override val memberVariables by lazy { typeDef.memberVariables.map { it.toBackendIr() } }
    override val memberFunctions by lazy { typeDef.memberFunctions.map { it.toBackendIr() as IrOverloadGroup<IrMemberFunction> } }
    override val constructor by lazy { typeDef.constructor!!.toBackendIr() }
    override val destructor by lazy { typeDef.destructor!!.toBackendIr() }
    override val declaredAt by lazy { typeDef.declaration.declaredAt }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is IrClassImpl) return false

        if (canonicalName != other.canonicalName) return false

        return true
    }

    override fun hashCode(): Int {
        return canonicalName.hashCode()
    }

    override fun toString() = "IrClassImpl[$canonicalName]"
}