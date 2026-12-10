package compiler.binding

import compiler.ast.AstAnnotation
import compiler.ast.expression.ArrayLiteralExpression
import compiler.ast.expression.IdentifierExpression
import compiler.ast.type.TypeMutability
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.expression.BoundArrayLiteralExpression
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundIdentifierExpression
import compiler.binding.expression.BoundInvocationExpression
import compiler.binding.impurity.ImpurityVisitor
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.BoundUnionTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.PurityViolationDiagnostic
import compiler.diagnostic.annotationNotApplicable
import compiler.diagnostic.annotationNotInterpretable
import compiler.diagnostic.disallowedAnnotation
import compiler.diagnostic.invalidAnnotationMember
import compiler.diagnostic.purityViolation
import compiler.diagnostic.valueNotAnnotatable
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class BoundAnnotation(
    val astNode: AstAnnotation,
    val expression: BoundExpression<*>,
    lazySubject: () -> AnnotationSubject,
) : SemanticallyAnalyzable {
    internal val subject by lazy(lazySubject)
    private val seanHelper = SeanHelper()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        seanHelper.phase1(diagnosis) {
            if (subject.annotationTarget == null) {
                diagnosis.disallowedAnnotation(this)
            }
            expression.semanticAnalysisPhase1(diagnosis)
        }
    }

    var type: BoundTypeReference? by seanHelper.resultOfPhase2(false)
        private set

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        seanHelper.phase2(diagnosis) {
            expression.semanticAnalysisPhase2(diagnosis)
            type = expression.type
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        expression.semanticAnalysisPhase3(diagnosis)
        val visitor = ImpurityVisitor { impurity ->
            diagnosis.purityViolation(impurity, PurityViolationDiagnostic.SideEffectBoundary.Annotation(this@BoundAnnotation))
        }
        expression.visitReadsBeyond(expression.context, visitor)
        expression.visitWritesBeyond(expression.context, visitor)

        if (validateSelfType(diagnosis)) {
            validateApplicability(diagnosis)
            validateInterpretability(diagnosis)
        }
        validateMembersOfAnnotatableClass(diagnosis)
    }

    /** the class of the annotation value, if it could be determined. Available after phase 2. */
    private val annotationClass: BoundBaseType?
        get() = (type as? RootResolvedTypeReference)?.baseType

    /**
     * If this is a `Suppress` annotation (see [EmergeConstants.CoreModule.Annotations.SUPPRESS_TYPE_NAME]):
     * the canonical names of the atoms naming the suppressed diagnostics, as matched by
     * [compiler.diagnostic.Diagnostic.suppressionKey]. `null` if this is not a `Suppress` annotation or if it is not
     * written as `Suppress(<atom>)`. Available after phase 2.
     */
    fun getSuppressedDiagnosticTypes(): Set<CanonicalElementName.BaseType>? {
        if (annotationClass?.canonicalName != EmergeConstants.CoreModule.Annotations.SUPPRESS_TYPE_NAME) {
            return null
        }

        val invocation = getDirectConstructorInvocation() ?: return null
        val argument = invocation.declaration.argumentExpressions.singleOrNull() ?: return null
        if (argument !is IdentifierExpression) {
            return null
        }
        val atom = atomReferredToBy(invocation.valueArguments.single()) ?: return null
        return setOf(atom.canonicalName)
    }

    /**
     * If this is an `Annotatable` annotation (see [EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME]): the
     * canonical names of the atoms naming the targets, see [AnnotationSubject.annotationTarget]. `null` if this is
     * not an `Annotatable` annotation or if it is not written as `Annotatable([<atoms>])`. Available after phase 2.
     */
    fun getAnnotationTargets(): Set<CanonicalElementName.BaseType>? {
        if (annotationClass?.canonicalName != EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME) {
            return null
        }

        val invocation = getDirectConstructorInvocation() ?: return null
        val argument = invocation.declaration.argumentExpressions.singleOrNull() ?: return null
        if (argument !is ArrayLiteralExpression || argument.elements.any { it !is IdentifierExpression }) {
            return null
        }
        val boundArgument = invocation.valueArguments.single() as? BoundArrayLiteralExpression ?: return null
        return boundArgument.elements
            .map { element -> atomReferredToBy(element)?.canonicalName ?: return null }
            .toSet()
    }

    /**
     * @return the invocation of the constructor of the annotation class if the annotation is written as
     * `ClassName(<arguments>)`, `null` otherwise
     */
    private fun getDirectConstructorInvocation(): BoundInvocationExpression? {
        val invocation = expression as? BoundInvocationExpression ?: return null
        if (invocation.receiverExpression != null || invocation.declaration.targetExpression !is IdentifierExpression) {
            return null
        }
        return invocation
    }

    /**
     * @return the atom if [expression] names an atom directly (e.g. `SideEffectInCondition`), as opposed to e.g.
     * a variable holding an atom
     */
    private fun atomReferredToBy(expression: BoundExpression<*>): BoundBaseType? {
        val referral = (expression as? BoundIdentifierExpression)?.referral as? BoundIdentifierExpression.ReferringType
        return referral?.atom
    }

    private fun atomOf(type: BoundTypeReference?): BoundBaseType? {
        return (type as? RootResolvedTypeReference)?.baseType?.takeIf { it.isAtom }
    }

    /**
     * @return whether the type of the annotation value is valid
     */
    private fun validateSelfType(diagnosis: Diagnosis): Boolean {
        val localType = expression.type
        if (localType !is RootResolvedTypeReference || !localType.baseType.annotations.anyOfType(EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME)) {
            diagnosis.valueNotAnnotatable(this@BoundAnnotation)
            return false
        }

        val assignabilityError = localType.evaluateAssignabilityTo(
            expression.context.swCtx.getTopType(Span.UNKNOWN).withMutability(TypeMutability.IMMUTABLE),
            astNode.span,
        )
        if (assignabilityError != null) {
            diagnosis.add(assignabilityError)
            return false
        }

        return true
    }

    private fun validateApplicability(diagnosis: Diagnosis) {
        val localAnnotationClass = annotationClass ?: return
        val target = subject.annotationTarget ?: return // reported in phase 1
        val allowedTargets = localAnnotationClass.annotationTargets ?: return // the annotation class is erroneous
        if (target !in allowedTargets) {
            diagnosis.annotationNotApplicable(this, localAnnotationClass.canonicalName, target, allowedTargets)
        }
    }

    private fun validateInterpretability(diagnosis: Diagnosis) {
        val localAnnotationClass = annotationClass ?: return
        when (localAnnotationClass.canonicalName) {
            EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME -> if (getAnnotationTargets() == null) {
                diagnosis.annotationNotInterpretable(this, localAnnotationClass.canonicalName, "${localAnnotationClass.simpleName}([<atoms>])")
            }
            EmergeConstants.CoreModule.Annotations.SUPPRESS_TYPE_NAME -> if (getSuppressedDiagnosticTypes() == null) {
                diagnosis.annotationNotInterpretable(this, localAnnotationClass.canonicalName, "${localAnnotationClass.simpleName}(<atom>)")
            }
        }
    }

    private fun validateMembersOfAnnotatableClass(diagnosis: Diagnosis) {
        val localType = type
        if (localType !is RootResolvedTypeReference || localType.baseType.canonicalName != EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME) {
            return
        }

        val localSubject = subject
        if (localSubject !is BoundBaseType) {
            // not applicable, reported by validateApplicability
            return
        }

        localSubject.memberVariables.forEach { validateMemberOfAnnotatableClass(it, diagnosis) }
    }

    private fun validateMemberOfAnnotatableClass(member: BoundBaseTypeMemberVariable, diagnosis: Diagnosis) {
        if (member.isReAssignable) {
            diagnosis.invalidAnnotationMember(member, this, "members must be immutable", member.entryDeclaration.variableDeclaration.varToken?.span)
            return
        }

        val localType = member.type ?: return
        // if null the compilation errors because unknown type

        if (!isValidAnnotationMemberType(localType)) {
            diagnosis.invalidAnnotationMember(member, this, "members must be numbers, booleans, strings, atoms, unions of atoms or const arrays of these")
            return
        }
    }

    private fun isValidAnnotationMemberType(type: BoundTypeReference): Boolean {
        return when (type) {
            is BoundUnionTypeReference -> type.components.all { atomOf(it) != null }
            is RootResolvedTypeReference -> when {
                type.baseType.isCoreScalar -> true
                type.baseType.isAtom -> true
                type.baseType.canonicalName == EmergeConstants.CoreModule.STRING_TYPE_NAME -> true
                type.baseType.canonicalName == EmergeConstants.CoreModule.ARRAY_TYPE_NAME -> {
                    val elementType = type.arguments?.singleOrNull()?.type
                    type.mutability == TypeMutability.IMMUTABLE && elementType != null && isValidAnnotationMemberType(elementType)
                }
                else -> false
            }
            else -> false
        }
    }
}
