package compiler.diagnostic

import compiler.binding.type.RootResolvedTypeReference
import compiler.ast.*
import compiler.ast.expression.MemberAccessExpression
import compiler.ast.type.*
import compiler.binding.*
import compiler.binding.basetype.*
import compiler.binding.context.CTContext
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.effect.VariableLifetime
import compiler.binding.expression.*
import compiler.binding.impurity.Impurity
import compiler.binding.type.*
import compiler.lexer.IdentifierToken
import compiler.lexer.KeywordToken
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import java.math.BigInteger

fun Diagnosis.consecutive(message: String, span: Span = Span.UNKNOWN) {
    add(ConsecutiveFaultDiagnostic(message, span))
}

fun Diagnosis.unknownType(erroneousType: ErroneousType) {
    val localName = (erroneousType.astNode as? NamedTypeReference)?.simpleName
    add(UnknownTypeDiagnostic(
        erroneousType.astNode,
        localName != null && erroneousType.context.hasUnresolvableImportForSimpleName(localName),
    ))
}

fun Diagnosis.typeParameterUnavailableWithoutReceiver(reference: AstSimpleTypeReference, parameter: BoundTypeParameter) {
    add(TypeParameterUnavailableWithoutReceiverDiagnostic(reference, parameter.astNode))
}

fun Diagnosis.ambiguousType(errorneousType: ErroneousType) {
    val localName = (errorneousType.astNode as? NamedTypeReference)?.simpleName
    add(AmbiguousTypeReferenceDiagnostic(
        errorneousType.astNode,
        errorneousType.candidates.map { it.canonicalName },
        localName != null && errorneousType.context.hasAmbiguousImportOrDeclarationsForSimpleName(localName),
    ))
}

fun Diagnosis.simplifiableIntersectionType(verbose: AstIntersectionType, simpler: BoundTypeReference) {
    add(SimplifiableIntersectionTypeDiagnostic(verbose, simpler))
}

fun Diagnosis.illegalIntersectionType(ref: BoundIntersectionTypeReference, reason: String) {
    add(IllegalIntersectionTypeDiagnostic(reason, ref.span ?: Span.UNKNOWN))
}

fun Diagnosis.simplifiableUnionType(verbose: AstUnionType, simpler: BoundTypeReference) {
    add(SimplifiableUnionTypeDiagnostic(verbose, simpler))
}

fun Diagnosis.valueNotAssignable(targetType: BoundTypeReference, sourceType: BoundTypeReference, reason: String, assignmentLocation: Span) {
    add(ValueNotAssignableDiagnostic(targetType, sourceType, reason, assignmentLocation))
}

fun Diagnosis.undefinedIdentifier(expr: IdentifierToken, messageOverride: String? = null) {
    add(UndefinedIdentifierDiagnostic(expr, messageOverride))
}

fun Diagnosis.typeNotAValue(reference: IdentifierToken) {
    add(TypeNotAValueDiagnostic(reference))
}

/**
 * @param acceptedDeclaration The declaration that is accepted by the compiler as the first / actual one
 * @param additionalDeclaration The erroneous declaration; is rejected (instead of accepted)
 */
fun Diagnosis.variableDeclaredMoreThanOnce(acceptedDeclaration: VariableDeclaration, additionalDeclaration: VariableDeclaration) {
    add(MultipleVariableDeclarationsDiagnostic(acceptedDeclaration, additionalDeclaration))
}

fun Diagnosis.globalVariableNotInitialized(variable: BoundVariable) {
    add(GlobalVariableNotInitializedDiagnostic(variable.declaration))
}

fun Diagnosis.useOfUninitializedVariable(variable: BoundVariable, access: BoundIdentifierExpression, maybeInitialized: Boolean) {
    add(VariableAccessedBeforeInitializationDiagnostic(variable.declaration, access.declaration, maybeInitialized))
}

fun Diagnosis.parameterDeclaredMoreThanOnce(firstDeclaration: VariableDeclaration, additionalDeclaration: VariableDeclaration) {
    add(MultipleParameterDeclarationsDiagnostic(firstDeclaration, additionalDeclaration))
}

fun Diagnosis.variableTypeNotDeclared(kind: BoundVariable.Kind, name: String, declaredAt: Span) {
    add(MissingVariableTypeDiagnostic(kind, name, declaredAt))
}

fun Diagnosis.ownTypeArgument(argument: BoundTypeArgument) {
    add(OwnTypeArgumentDiagnostic(argument.span ?: Span.UNKNOWN))
}

fun Diagnosis.ownTypeParameterBound(parameter: BoundTypeParameter) {
    add(OwnTypeParameterBoundDiagnostic(parameter.astNode))
}

fun Diagnosis.wildcardTypeArgumentWithVariance(argument: BoundTypeArgument) {
    add(WildcardTypeArgumentWithVarianceDiagnostic(argument.astNode))
}

fun Diagnosis.varianceOnFunctionTypeParameter(parameter: BoundTypeParameter) {
    add(VarianceOnFunctionTypeParameterDiagnostic(parameter.astNode))
}

fun Diagnosis.unsupportedVarianceOnBaseTypeTypeParameter(parameter: BoundTypeParameter) {
    add(UnsupportedDeclarationSiteVarianceDiagnostic(parameter.astNode))
}

fun Diagnosis.varianceOnInvocationTypeArgument(argument: BoundTypeArgument) {
    add(VarianceOnInvocationTypeArgumentDiagnostic(argument.astNode))
}

fun Diagnosis.wildcardTypeArgumentOnInvocation(argument: BoundTypeArgument) {
    add(WildcardTypeArgumentOnInvocationDiagnostic(argument.astNode))
}

fun Diagnosis.unsupportedTypeUsageVariance(useSite: TypeUseSite, erroneousVariance: TypeVariance) {
    add(UnsupportedTypeUsageVarianceDiagnostic(useSite, erroneousVariance))
}

fun Diagnosis.accessorContractViolation(accessor: FunctionDeclaration, message: String, span: Span) {
    add(AccessorContractViolationDiagnostic(accessor, message, span))
}

fun Diagnosis.accessorCapturesSelf(accessor: BoundDeclaredFunction, receiverParam: BoundParameter) {
    val actionPhrase = when (accessor.attributes.firstAccessorAttribute!!.kind) {
        AccessorKind.Read -> "retrieve data from"
        AccessorKind.Write -> "write data to"
    }
    add(AccessorContractViolationDiagnostic(
        accessor.declaration,
        "Accessors must not capture the object they $actionPhrase. Declare the `${receiverParam.name}` parameter as ${VariableOwnership.BORROWED.keyword.text}",
        receiverParam.declaration.ownership?.second?.span
            ?: receiverParam.declaration.span,
    ))
}

fun Diagnosis.multipleAccessorsOnBaseType(virtualMemberName: String, kind: AccessorKind, accessors: List<BoundMemberFunction>) {
    add(MultipleAccessorsForVirtualMemberVariableDiagnostic(virtualMemberName, kind, accessors.map { it.declaration }))
}

fun Diagnosis.multipleAccessorsOnPackage(virtualMemberName: String, kind: AccessorKind, accessors: List<BoundDeclaredFunction>) {
    add(MultipleAccessorsForVirtualMemberVariableDiagnostic(virtualMemberName, kind, accessors.map { it.declaration }))
}

fun Diagnosis.getterAndSetterWithDifferentType(virtualMemberName: String, getter: BoundMemberFunction, setter: BoundMemberFunction) {
    add(GetterAndSetterHaveDifferentTypesDiagnostics(getter.declaration, setter.declaration))
}

fun Diagnosis.getterAndSetterWithDifferentType(virtualMemberName: String, getter: BoundDeclaredFunction, setter: BoundDeclaredFunction) {
    add(GetterAndSetterHaveDifferentTypesDiagnostics(getter.declaration, setter.declaration))
}

fun Diagnosis.ambiguousMemberVariableRead(
    read: BoundMemberVariableReadExpression,
    members: Collection<BoundBaseTypeMemberVariable>,
    getters: Collection<BoundFunction>,
) {
    add(AmbiguousMemberVariableAccessDiagnostic(
        read.memberName,
        AccessorKind.Read,
        members.map { it. entryDeclaration },
        getters.map { it.declaredAt },
        read.declaration.memberName.span,
    ))
}

fun Diagnosis.ambiguousMemberVariableWrite(
    write: BoundObjectMemberAssignmentStatement,
    members: Collection<BoundBaseTypeMemberVariable>,
    setters: Collection<BoundFunction>,
) {
    add(AmbiguousMemberVariableAccessDiagnostic(
        write.memberName,
        AccessorKind.Write,
        members.map { it.entryDeclaration },
        setters.map { it.declaredAt },
        write.declaration.targetExpression.memberName.span,
    ))
}

fun Diagnosis.illegalAssignment(message: String, assignmentStatement: BoundAssignmentStatement<*>) {
    add(IllegalAssignmentDiagnostic(message, assignmentStatement))
}

fun Diagnosis.illegalFunctionBody(function: FunctionDeclaration) {
    add(IllegalFunctionBodyDiagnostic(function))
}

fun Diagnosis.missingFunctionBody(function: FunctionDeclaration) {
    add(MissingFunctionBodyDiagnostic(function))
}

fun Diagnosis.inefficientAttributes(message: String, attributes: Collection<AstFunctionAttribute>) {
    add(ModifierInefficiencyDiagnostic(message, attributes))
}

fun Diagnosis.conflictingAttributes(attributes: Collection<AstFunctionAttribute>) {
    add(ConflictingFunctionAttributesDiagnostic(attributes))
}

fun Diagnosis.invalidMemberVariableAttribute(attribute: KeywordToken, reason: String) {
    add(InvalidBaseTypeMemberVariableAttributeDiagnostic(reason, attribute.span))
}

fun Diagnosis.duplicateMemberVariableAttributes(firstMention: KeywordToken, duplicates: List<KeywordToken>) {
    add(DuplicateMemberVariableAttributeDiagnostic(duplicates))
}

fun Diagnosis.decoratingMemberVariableWithoutConstructorInitialization(memberVar: BoundBaseTypeMemberVariable) {
    add(DecoratingMemberVariableWithoutConstructorInitializationDiagnostic(memberVar.entryDeclaration, memberVar.attributes.firstDecoratesAttribute!!))
}

fun Diagnosis.constClassMemberNotConst(memberVar: BoundBaseTypeMemberVariable, classDef: BoundBaseType, type: BoundTypeReference) {
    add(ConstClassMemberNotConstDiagnostic(memberVar.entryDeclaration, classDef.simpleName, type))
}

fun Diagnosis.decoratingMemberVariableWithNonReadType(memberVar: BoundBaseTypeMemberVariable, actualMutability: TypeMutability) {
    add(DecoratingMemberVariableWithNonReadTypeDiagnostic(
        memberVar.entryDeclaration,
        actualMutability,
    ))
}

fun Diagnosis.toplevelFunctionWithOverrideAttribute(attr: AstFunctionAttribute.Override) {
    add(ToplevelFunctionWithOverrideAttributeDiagnostic(attr.attributeName))
}

fun Diagnosis.unsupportedCallingConvention(attr: AstFunctionAttribute.External, supportedConventions: Set<String>) {
    add(UnsupportedCallingConventionDiagnostic(attr, supportedConventions))
}

fun Diagnosis.unconventionalTypeName(name: IdentifierToken, convention: UnconventionalTypeNameDiagnostic.ViolatedConvention) {
    add(UnconventionalTypeNameDiagnostic(name, convention))
}

fun Diagnosis.illegalSupertype(ref: TypeReference, reason: String) {
    add(IllegalSupertypeDiagnostic(ref, reason))
}

fun Diagnosis.immediateWildcardTypeArgumentOnSupertype(argument: AstTypeArgument, parameter: TypeParameter?) {
    add(ImmediateWildcardTypeArgumentOnSupertypeDiagnostic(argument, parameter))
}

fun Diagnosis.immediateVariantTypeArgumentOnSupertype(argument: AstTypeArgument) {
    add(ImmediateVariantTypeArgumentOnSupertypeDiagnostic(argument))
}

fun Diagnosis.duplicateSupertype(ref: AstSimpleTypeReference) {
    add(DuplicateSupertypeDiagnostic(ref))
}

fun Diagnosis.missingTokenModifier(baseType: BoundBaseType, reason: MissingTokenModifierDiagnostic.Reason) {
    add(MissingTokenModifierDiagnostic(baseType.declaration, reason))
}

fun Diagnosis.constTokenBaseType(baseType: BoundBaseType) {
    add(ConstTokenDiagnostic(baseType.simpleName, baseType.superTypes.span.takeUnless { it == Span.UNKNOWN } ?: baseType.declaration.declaredAt))
}

fun Diagnosis.tokenInheritsNonToken(baseType: BoundBaseType) {
    add(TokenInheritsNonTokenDiagnostic(baseType.simpleName, baseType.superTypes.span.takeUnless { it == Span.UNKNOWN } ?: baseType.declaration.declaredAt))
}

fun Diagnosis.constTokenReference(baseType: BoundBaseType, referenceAt: Span) {
    add(ConstTokenDiagnostic(baseType.simpleName, referenceAt))
}

fun Diagnosis.mutabilityOnSupertype(ref: AstSimpleTypeReference) {
    add(MutabilityOnSupertypeDiagnostic(ref))
}

fun Diagnosis.redundantMutabilityOnSupertype(ref: AstSimpleTypeReference, reason: String) {
    add(RedundantMutabilityOnSupertypeDiagnostic(ref, reason))
}

fun Diagnosis.cyclicInheritance(type: BoundBaseType, involvingSupertype: BoundSupertypeDeclaration) {
    add(CyclicInheritanceDiagnostic(type.declaration, involvingSupertype))
}

fun Diagnosis.expansiveInheritance(type: BoundBaseType, involvingSupertype: BoundSupertypeDeclaration) {
    add(ExpansiveInheritanceDiagnostic(type.declaration, involvingSupertype))
}

fun Diagnosis.duplicateBaseTypes(packageName: CanonicalElementName.Package, duplicates: List<BoundBaseType>) {
    add(DuplicateBaseTypesDiagnostic(packageName, duplicates.map { it.declaration }))
}

fun Diagnosis.inconsistentTypeArgumentsOnDiamondInheritance(diamondRoot: BoundBaseType, parameter: BoundTypeParameter, inconsistentArgs: Set<BoundTypeArgument>, span: Span) {
    add(ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic(
        diamondRoot,
        parameter.astNode,
        inconsistentArgs,
        span,
    ))
}

fun Diagnosis.functionDoesNotOverride(function: BoundDeclaredBaseTypeMemberFunction) {
    add(SuperFunctionForOverrideNotFoundDiagnostic(function.declaration, function.ownerBaseType.superTypes.hasUnresolvedSupertypes))
}

fun Diagnosis.undeclaredOverride(function: BoundDeclaredFunction, onSupertype: BoundBaseType) {
    add(UndeclaredOverrideDiagnostic(function.declaration, onSupertype))
}

fun Diagnosis.staticFunctionDeclaredOverride(function: BoundDeclaredFunction) {
    add(StaticFunctionDeclaredOverrideDiagnostic(function.attributes.firstOverrideAttribute!!))
}

fun Diagnosis.memberFunctionImplementedOnInterface(function: BoundDeclaredBaseTypeMemberFunction) {
    add(MemberFunctionImplOnInterfaceDiagnostic(function.body!!.declaration.span))
}

fun Diagnosis.abstractInheritedFunctionNotImplemented(implementingType: BoundBaseType, functionToImplement: BoundMemberFunction) {
    add(AbstractInheritedFunctionNotImplementedDiagnostic(implementingType, functionToImplement))
}

fun Diagnosis.noMatchingFunctionOverload(
    context: CTContext,
    functionNameReference: IdentifierToken,
    receiverType: BoundTypeReference?,
    valueArguments: List<BoundExpression<*>>,
    functionDeclaredAtAll: Boolean,
    inapplicableCandidates: List<InvocationCandidateNotApplicableDiagnostic>,
) {
    if (inapplicableCandidates.size == 1) {
        add(inapplicableCandidates.single().asDiagnostic())
        return
    }

    add(UnresolvableFunctionOverloadDiagnostic(
        functionNameReference,
        receiverType,
        valueArguments.map { it.type },
        functionDeclaredAtAll,
        inapplicableCandidates,
        context.hasUnresolvableImportForSimpleName(functionNameReference.value),
        determineIsHidden = {
            receiverType is RootResolvedTypeReference
                && context.swCtx.isHiddenInCompiledModule(receiverType.baseType.canonicalName, functionNameReference.value)
        },
    ))
}

fun Diagnosis.missingCallArguments(
    context: CTContext,
    functionNameReference: IdentifierToken,
    receiverType: BoundTypeReference?,
    valueArguments: List<BoundExpression<*>>,
    missingArguments: List<BoundParameter>,
) {
    add(MissingCallArguments(
        functionNameReference = functionNameReference,
        receiverType = receiverType,
        parameterTypes = valueArguments.map { it.type },
        hasUnresolvableImportForFunctionName = context.hasUnresolvableImportForSimpleName(functionNameReference.value),
        missingArguments = missingArguments,
        determineIsHidden = {
            receiverType is RootResolvedTypeReference
                && context.swCtx.isHiddenInCompiledModule(receiverType.baseType.canonicalName, functionNameReference.value)
        },
    ))
}

fun Diagnosis.overloadSetHasNoDisjointParameter(overloadSet: BoundOverloadSet<*>) {
    val baseReporting = OverloadSetHasNoDisjointParameterDiagnostic(overloadSet)

    if (overloadSet.overloads.any { o -> o.parameterTypes.any { pt -> pt?.isErroneous ?: false } }) {
        return
    }

    // hypothesis / edge case to find: the problem is created by (multiple) inheritance _only_
    val allMemberFns = overloadSet.overloads.filterIsInstance<BoundMemberFunction>()
    if (allMemberFns.size < overloadSet.overloads.size) {
        // there are top-level functions at play
        add(baseReporting)
        return
    }

    val subtype = allMemberFns.first().ownerBaseType

    val onlyInheritedOverloads = allMemberFns.filter { it is InheritedBoundMemberFunction || it is PossiblyMixedInBoundMemberFunction }
    if (onlyInheritedOverloads.isEmpty() || BoundOverloadSet.areOverloadsDisjoint(onlyInheritedOverloads)) {
        // the member functions declared in the subtype clearly have an effect on the ambiguity of the overload-set
        add(baseReporting)
        return
    }

    val overloadsImportedBySupertype: MutableMap<BoundBaseType?, List<BoundMemberFunction>> = allMemberFns
        .flatMap { subtypeMemberFn ->
            if (subtypeMemberFn is InheritedBoundMemberFunction) {
                setOf(subtypeMemberFn)
            } else {
                subtypeMemberFn.overrides ?: emptySet()
            }

        }
        .groupBy { it.declaredOnType }
        .toMutableMap()
    overloadsImportedBySupertype.remove(null)
    @Suppress("UNCHECKED_CAST") // the remove(null) right before ensures exactly that
    overloadsImportedBySupertype as MutableMap<BoundBaseType, List<BoundMemberFunction>>

    val someSupertypeHasAmbiguity = overloadsImportedBySupertype.values.any {
        !BoundOverloadSet.areOverloadsDisjoint(it)
    }
    if (someSupertypeHasAmbiguity) {
        // the problem was inherited from one of the supertypes -> ignore, gets reported by the supertype
        consecutive("overload disjoint problem inherited into ${subtype.canonicalName} from a supertype", baseReporting.span)
        return
    }

    // the problem is created by multiple inheritance; find the subset of supertypes that creates the problem
    val supertypeOverloadsIterator = overloadsImportedBySupertype.iterator()
    while (supertypeOverloadsIterator.hasNext()) {
        val (supertype, _) = supertypeOverloadsIterator.next()
        val problemExistsWithoutThisSupertype = !BoundOverloadSet.areOverloadsDisjoint(
            overloadsImportedBySupertype.entries.asSequence()
                .filter { (k, _) -> k === supertype }
                .map { (_, overloads) -> overloads }
                .flatMap { it }
        )
        if (problemExistsWithoutThisSupertype) {
            supertypeOverloadsIterator.remove()
        }
    }

    check(overloadsImportedBySupertype.isNotEmpty()) {
        "This means that the problem is indeed created by member functions in the subtype. But that should have been caught earlier! ${subtype.canonicalName}"
    }
    add(MultipleInheritanceIssueDiagnostic(
        baseReporting,
        overloadsImportedBySupertype.keys,
        subtype,
    ))
}

fun Diagnosis.unresolvableConstructor(nameToken: IdentifierToken, valueArguments: List<BoundExpression<*>>, functionsWithNameAvailable: Boolean) {
    add(UnresolvableConstructorDiagnostic(nameToken, valueArguments.map { it.type }, functionsWithNameAvailable))
}

fun Diagnosis.unresolvableMemberVariable(accessExpression: MemberAccessExpression, hostType: BoundTypeReference?) {
    add(UnresolvedMemberVariableDiagnostic(accessExpression, hostType))
}

fun Diagnosis.ambiguousOrRedundantImports(imports: Iterable<BoundImportDeclaration>, simpleName: String) {
    val declarations = imports.map { it.declaration }
    val sourceTargets = declarations.flatMap { declaration ->
        val packageName = CanonicalElementName.Package(declaration.packageIdentifiers.map { it.value })
        declaration.symbols
            .filter { declaration.localName(it) == simpleName }
            .map { symbol -> packageName to symbol.value }
    }
    if (sourceTargets.distinct().size == 1) {
        // all importing the same element
        add(RedundantImportsDiagnostic(declarations, simpleName))
    } else {
        add(AmbiguousImportsDiagnostic(declarations, simpleName))
    }
}

fun Diagnosis.implicitlyEvaluatingAStatement(statement: BoundExecutable<*>) {
    add(ImplicitlyEvaluatedStatementDiagnostic(statement.declaration))
}

fun Diagnosis.ambiguousInvocation(invocation: BoundInvocationExpression, candidates: List<BoundFunction>) {
    add(AmbiguousInvocationDiagnostic(invocation.declaration, candidates))
}

fun Diagnosis.typeDeductionError(message: String, location: Span) {
    add(TypeDeductionErrorDiagnostic(message, location))
}

fun Diagnosis.circularVariableInitialization(variable: BoundVariable) {
    add(CircularVariableInitializationDiagnostic(variable.declaration))
}

fun Diagnosis.explicitInferTypeWithArguments(type: NamedTypeReference) {
    add(ExplicitInferTypeWithArgumentsDiagnostic(type))
}

fun Diagnosis.explicitInferTypeNotAllowed(type: TypeReference) {
    add(ExplicitInferTypeNotAllowedDiagnostic(type))
}

fun Diagnosis.functionIsMissingAttribute(
    function: BoundFunction,
    usageRequiringModifierAt: Span,
    missingAttribute: AstFunctionAttribute,
    reason: String?,
) {
    add(FunctionMissingAttributeDiagnostic(function, usageRequiringModifierAt, missingAttribute, reason))
}

fun Diagnosis.externalMemberFunction(function: BoundDeclaredFunction) {
    add(ExternalMemberFunctionDiagnostic(function.declaration, function.attributes.externalAttribute!!.attributeName))
}

fun Diagnosis.nonVirtualMemberFunctionWithReceiver(function: BoundDeclaredBaseTypeMemberFunction, reason: String) {
    add(NonVirtualMemberFunctionWithReceiverDiagnostic(function.declaration, reason))
}

fun Diagnosis.notAllMemberVariablesInitialized(uninitializedMembers: Collection<BoundBaseTypeMemberVariable>, usedAt: Span) {
    add(NotAllMemberVariablesInitializedDiagnostic(
        uninitializedMembers.map { it.entryDeclaration },
        usedAt
    ))
}

fun Diagnosis.notAllMixinsInitialized(uninitializedMixins: Collection<BoundMixinStatement>, usedAt: Span) {
    add(ObjectUsedBeforeMixinInitializationDiagnostic(uninitializedMixins.minBy { it.declaration.span.fromLineNumber }.declaration, usedAt))
}

fun Diagnosis.useOfUninitializedMember(member: BoundBaseTypeMemberVariable, access: MemberAccessExpression) {
    add(
        UseOfUninitializedClassMemberVariableDiagnostic(
            member.entryDeclaration,
            access.memberName.span,
        )
    )
}

fun Diagnosis.explicitOwnershipNotAllowed(variable: BoundVariable) {
    add(ExplicitOwnershipNotAllowedDiagnostic(variable.declaration.ownership!!.second))
}

fun Diagnosis.variableUsedAfterLifetime(read: BoundIdentifierExpression.ReferringVariable, deadState: VariableLifetime.State.Dead) {
    add(VariableUsedAfterLifetimeDiagnostic(read.variable.declaration, read.span, deadState.lifetimeEndedAt, deadState.maybe))
}

fun Diagnosis.lifetimeEndingCaptureInLoop(read: BoundIdentifierExpression.ReferringVariable) {
    add(LifetimeEndingCaptureInLoopDiagnostic(read.variable.declaration, read.span))
}

fun Diagnosis.frozenVariableUsedAsMutable(read: BoundIdentifierExpression.ReferringVariable, frozenState: VariableLifetime.State.Frozen) {
    add(FrozenVariableUsedAsMutableDiagnostic(read.variable.declaration, read.span, frozenState.frozenAt))
}

fun Diagnosis.freezingInLoop(read: BoundIdentifierExpression.ReferringVariable) {
    add(FreezingInLoopDiagnostic(read.variable.declaration, read.span))
}

fun Diagnosis.borrowedVariableCaptured(variable: BoundVariable, captureAt: Span) {
    add(BorrowedVariableCapturedDiagnostic(variable.declaration, captureAt))
}

fun Diagnosis.simultaneousIncompatibleBorrows(
    variable: BoundVariable,
    firstBorrowStartedAt: Span,
    firstBorrowMutability: TypeMutability,
    secondBorrowStartedAt: Span,
    secondBorrowMutability: TypeMutability,
) {
    add(SimultaneousIncompatibleBorrowsDiagnostic(
        variable.declaration,
        firstBorrowStartedAt,
        firstBorrowMutability,
        secondBorrowStartedAt,
        secondBorrowMutability,
    ))
}

/**
 * An expression is used in a way that requires it to be non-null but the type of the expression is nullable.
 * @param nullableExpression The expression that could evaluate to null and thus case an NPE
 * @see BoundTypeReference.isExplicitlyNullable
 */
fun Diagnosis.unsafeObjectTraversal(nullableExpression: BoundExpression<*>, faultyAccessOperator: OperatorToken) {
    add(UnsafeObjectTraversalDiagnostic(nullableExpression, faultyAccessOperator))
}

fun Diagnosis.superfluousSafeObjectTraversal(nonNullExpression: BoundExpression<*>, superfluousSafeOperator: OperatorToken) {
    add(SuperfluousSafeObjectTraversal(nonNullExpression, superfluousSafeOperator))
}

fun Diagnosis.overrideDropsNothrow(override: BoundMemberFunction, superFunction: BoundMemberFunction) {
    add(OverrideDropsNothrowDiagnostic(override, superFunction))
}

fun Diagnosis.overrideRestrictsVisibility(override: BoundMemberFunction, superFunction: BoundMemberFunction) {
    add(OverrideRestrictsVisibilityDiagnostic(override, superFunction))
}

fun Diagnosis.overrideAccessorDeclarationMismatch(override: BoundMemberFunction, superFunction: BoundMemberFunction) {
    add(OverrideAccessorDeclarationMismatchDiagnostic(override, superFunction))
}

fun Diagnosis.overridingParameterExtendsOwnership(override: BoundParameter, superParameter: BoundParameter) {
    add(ExtendingOwnershipOverrideDiagnostic(override, superParameter))
}

fun Diagnosis.overridingParameterNarrowsType(override: BoundParameter, superParameter: BoundParameter, assignabilityDiagnostic: Diagnostic) {
    add(assignabilityDiagnostic.wrapIfMismatch { NarrowingParameterTypeOverrideDiagnostic(override, superParameter, it) })
}

fun Diagnosis.incompatibleReturnTypeOnOverride(override: BoundDeclaredBaseTypeMemberFunction, inheritedFn: InheritedBoundMemberFunction, error: Diagnostic) {
    add(error.wrapIfMismatch { IncompatibleReturnTypeOnOverrideDiagnostic(override.declaration, inheritedFn, it) })
}

fun Diagnosis.nothrowViolatingInvocation(invocation: BoundInvocationExpression, boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
    add(NothrowViolationDiagnostic.ThrowingInvocation(invocation, boundary))
}

fun Diagnosis.nothrowViolatingNotNullAssertion(assertion: BoundNotNullExpression, boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
    add(NothrowViolationDiagnostic.NotNullAssertion(assertion.declaration, boundary))
}

fun Diagnosis.nothrowViolatingCast(cast: BoundCastExpression, boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
    add(NothrowViolationDiagnostic.StrictCast(cast.declaration, boundary))
}

fun Diagnosis.throwStatementInNothrowContext(statement: BoundThrowExpression, boundary: NothrowViolationDiagnostic.SideEffectBoundary) {
    add(NothrowViolationDiagnostic.ThrowStatement(statement.declaration, boundary))
}

fun Diagnosis.breakOutsideOfLoop(breakStatement: BoundBreakExpression) {
    add(BreakOutsideOfLoopDiagnostic(breakStatement.declaration))
}

fun Diagnosis.continueOutsideOfLoop(continueStatement: BoundContinueExpression) {
    add(ContinueOutsideOfLoopDiagnostic(continueStatement.declaration))
}

fun Diagnosis.missingReturnValue(returnStatement: BoundReturnExpression, expectedType: BoundTypeReference) {
    add(MissingReturnValueDiagnostic(returnStatement.declaration, expectedType,))
}

fun Diagnosis.uncertainTermination(function: BoundDeclaredFunction) {
    add(UncertainTerminationDiagnostic(function))
}

fun Diagnosis.unreachableCode(terminatingCode: BoundExecutable<*>, unreachableCode: BoundExecutable<*>) {
    add(UnreachableCodeDiagnostic(terminatingCode.declaration, unreachableCode.declaration))
}

fun Diagnosis.conditionIsNotBoolean(condition: BoundExpression<*>) {
    val location = condition.declaration.span
    if (condition.type == null) {
        return consecutive("The condition must evaluate to Bool, cannot determine type", location)
    }

    add(ConditionNotBooleanDiagnostic(condition, location))
}

fun Diagnosis.typeParameterNameConflict(originalType: BoundTypeReference, conflicting: BoundTypeParameter) {
    add(TypeParameterNameConflictDiagnostic(originalType, conflicting))
}

fun Diagnosis.typeParameterBoundedByItself(parameter: TypeParameter, selfReference: TypeReference) {
    add(TypeParameterBoundedByItselfDiagnostic(parameter, selfReference.span ?: parameter.span))
}

fun Diagnosis.duplicateBaseTypeMembers(typeDef: BoundBaseType, duplicateMembers: Set<BoundBaseTypeMemberVariable>) {
    add(DuplicateBaseTypeMemberDiagnostic(typeDef, duplicateMembers))
}

fun Diagnosis.mutationInCondition(conditionImpurity: Impurity) {
    add(MutationInConditionDiagnostic(conditionImpurity))
}

fun Diagnosis.incorrectPackageDeclaration(name: AstPackageName, expected: CanonicalElementName.Package) {
    add(IncorrectPackageDeclarationDiagnostic(name, expected))
}

fun Diagnosis.integerLiteralOutOfRange(literal: Expression, expectedType: BoundBaseType, expectedRange: ClosedRange<BigInteger>) {
    add(IntegerLiteralOutOfRangeDiagnostic(literal, expectedType, expectedRange))
}

fun Diagnosis.multipleClassConstructors(additionalCtors: Collection<BaseTypeConstructorDeclaration>) {
    add(MultipleClassConstructorsDiagnostic(additionalCtors))
}

fun Diagnosis.mixinNotAllowed(mixin: BoundMixinStatement) {
    add(MixinNotAllowedDiagnostic(mixin.declaration))
}

fun Diagnosis.illegalMixinRepetition(mixin: BoundMixinStatement, repetition: ExecutionScopedCTContext.Repetition) {
    add(IllegalMixinRepetitionDiagnostic(mixin.declaration, repetition))
}

fun Diagnosis.unusedMixin(mixin: BoundMixinStatement) {
    add(UnusedMixinDiagnostic(mixin.declaration))
}

fun Diagnosis.multipleClassDestructors(additionalDtors: Collection<BaseTypeDestructorDeclaration>) {
    add(MultipleClassDestructorsDiagnostic(additionalDtors))
}

fun Diagnosis.entryNotAllowedOnBaseType(baseType: BoundBaseType, boundEntry: BoundBaseTypeEntry<*>) {
    add(EntryNotAllowedInBaseTypeDiagnostic(baseType.kind, boundEntry.entryDeclaration))
}

fun Diagnosis.entryNotAllowedOnBaseType(baseType: BoundBaseType, entry: BaseTypeEntryDeclaration) {
    add(EntryNotAllowedInBaseTypeDiagnostic(baseType.kind, entry, if (baseType.isAtom) "atoms" else baseType.kind.namePlural))
}

fun Diagnosis.virtualAndActualMemberVariableNameClash(memberVar: BaseTypeMemberVariableDeclaration, clashingAccessors: List<BoundMemberFunction>) {
    add(VirtualAndActualMemberVariableNameClashDiagnostic(memberVar, clashingAccessors))
}

fun Diagnosis.elementNotAccessible(element: DefinitionWithVisibility, visibility: BoundVisibility, accessAt: Span) {
    add(ElementNotAccessibleDiagnostic(element, visibility, accessAt))
}

fun Diagnosis.missingModuleDependency(element: DefinitionWithVisibility, accessAt: Span, moduleOfAccessedElement: CanonicalElementName.Package, moduleOfAccess: CanonicalElementName.Package) {
    add(MissingModuleDependencyDiagnostic(element, accessAt, moduleOfAccessedElement, moduleOfAccess))
}

fun Diagnosis.visibilityTooBroad(owningModule: CanonicalElementName.Package, visibilityDeclaration: BoundVisibility.PackageScope) {
    add(PackageVisibilityTooBroadDiagnostic(owningModule, visibilityDeclaration.packageName, visibilityDeclaration.astNode.sourceLocation))
}

fun Diagnosis.visibilityNotAllowedOnVariable(variable: BoundVariable) {
    add(VisibilityNotAllowedOnVariableDiagnostic(variable))
}

fun Diagnosis.visibilityShadowed(element: DefinitionWithVisibility, contextVisibility: BoundVisibility) {
    add(ShadowedVisibilityDiagnostic(element, contextVisibility))
}

fun Diagnosis.hiddenTypeExposed(type: BoundBaseType, exposedBy: DefinitionWithVisibility, exposedAt: Span) {
    add(HiddenTypeExposedDiagnostic(type, exposedBy, exposedAt))
}

fun Diagnosis.forbiddenCast(castOp: BoundCastExpression, reason: String, span: Span = castOp.declaration.span) {
    add(ForbiddenCastDiagnostic(castOp.declaration, reason, span))
}

fun Diagnosis.typeCheckAlwaysSucceeds(kind: TypeCheckKind, typeOfValue: BoundTypeReference, typeToCheck: BoundTypeReference, span: Span) {
    add(TypeCheckAlwaysSucceedsDiagnostic(kind, typeOfValue, typeToCheck, span))
}

fun Diagnosis.typeCheckNeverSucceeds(kind: TypeCheckKind, typeOfValue: BoundTypeReference, typeToCheck: BoundTypeReference, reason: String, span: Span) {
    add(TypeCheckNeverSucceedsDiagnostic(kind, typeOfValue, typeToCheck, reason, span))
}

fun Diagnosis.nullCheckOnNonNullableValue(value: BoundExpression<*>) {
    add(NullCheckingNonNullableValueDiagnostic(value.declaration))
}

fun Diagnosis.purityViolation(
    impurity: Impurity,
    boundary: PurityViolationDiagnostic.SideEffectBoundary
) {
    add(PurityViolationDiagnostic(impurity, boundary))
}

fun Diagnosis.disallowedAnnotation(annotation: BoundAnnotation, message: String? = null) {
    add(DisallowedAnnotationDiagnostic(annotation.astNode, message))
}

fun Diagnosis.annotationNotApplicable(
    annotation: BoundAnnotation,
    annotationType: CanonicalElementName.BaseType,
    target: CanonicalElementName.BaseType,
    allowedTargets: Set<CanonicalElementName.BaseType>,
) {
    add(AnnotationNotApplicableDiagnostic(annotation.astNode, annotationType, target, allowedTargets))
}

fun Diagnosis.annotationNotInterpretable(annotation: BoundAnnotation, annotationType: CanonicalElementName.BaseType, expectedForm: String) {
    add(AnnotationNotInterpretableDiagnostic(annotation.astNode, annotationType, expectedForm))
}

fun Diagnosis.valueNotAnnotatable(annotation: BoundAnnotation) {
    add(ValueNotAnnotatableDiagnostic(annotation.astNode, annotation.expression.type))
}

fun Diagnosis.invalidAnnotationMember(member: BoundBaseTypeMemberVariable, annotation: BoundAnnotation, reason: String, spanOverride: Span? = null) {
    add(InvalidAnnotationMemberDiagnostic(member.entryDeclaration, annotation.astNode, reason, spanOverride))
}

fun Diagnosis.whenBranchNeedsSubject(branch: AstWhenExpression.Branch) {
    add(WhenBranchNeedsSubjectDiagnostic(branch))
}

fun Diagnosis.whenNotExhaustive(whenKeyword: KeywordToken, result: WhenExhaustiveness.Result) {
    when (result) {
        is WhenExhaustiveness.Result.NotExhaustive -> add(WhenNotExhaustiveDiagnostic(whenKeyword, result.missingClasses, result.missesNull, null))
        is WhenExhaustiveness.Result.SubjectTypeIsOpen -> add(WhenNotExhaustiveDiagnostic(whenKeyword, emptySet(), false, result.reason))
        WhenExhaustiveness.Result.Exhaustive,
        WhenExhaustiveness.Result.Unknown -> {}
    }
}

fun Diagnosis.unreachableWhenElseBranch(elseKeyword: KeywordToken) {
    add(UnreachableWhenElseBranchDiagnostic(elseKeyword))
}
