package compiler.binding.type

import compiler.ast.type.TypeMutability
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.lexer.Span

/**
 * A value that may be a token ([BoundTypeReference.mayBeToken]) is not assignable to a type that cannot be one:
 * a token is never forgotten, and never frozen. This is that check, for the implementations of
 * [BoundTypeReference.unify] that decide assignability by more than delegating to another one.
 */
internal object TokenRule {
    /**
     * @return the reason why a value of [assigneeType] cannot be assigned to [targetType] by this rule, `null` if
     * the rule has no objection.
     */
    fun check(targetType: BoundTypeReference, assigneeType: BoundTypeReference, assignmentLocation: Span): ValueNotAssignableDiagnostic? {
        if (!assigneeType.mayBeToken || targetType.mayBeToken) {
            return null
        }
        if (targetType.mentionsTypeVariables || assigneeType.mentionsTypeVariables) {
            // not decided as long as a variable is not bound. The types of a call are checked again once they are
            // inferred; until then this rule must not fail the unification that is to find the bindings.
            return null
        }

        val reason = if (targetType.mutability == TypeMutability.IMMUTABLE && assigneeType.assignmentMutability == TypeMutability.OWN) {
            "a value of type $assigneeType may be a token, and a token cannot become const"
        } else {
            "a value of type $assigneeType may be a token, and $targetType cannot be one"
        }
        return ValueNotAssignableDiagnostic(targetType, assigneeType, reason, assignmentLocation)
    }

    /**
     * A value of [a] or of [b] that may be a token is not assignable to a common supertype that cannot be one,
     * and so that would be no supertype of both: of `Shape` and `Box<Clock>`, which have `NonToken` in common by
     * their classes, or of `own Clock` and `const Any`, whose mutabilities have `const` in common.
     *
     * @param common a supertype of [a] and [b] by all but this rule
     * @return [common] where it may be a token, or neither [a] nor [b] may be; else `read` instead of `const` if
     * that is all it takes, and `Any` of the mutability and nullability of [common] if not
     */
    fun keepInCommonSupertype(a: BoundTypeReference, b: BoundTypeReference, common: BoundTypeReference): BoundTypeReference {
        if (common.mayBeToken || (!a.mayBeToken && !b.mayBeToken)) {
            return common
        }
        if (a.mentionsTypeVariables || b.mentionsTypeVariables || common.mentionsTypeVariables) {
            // as in check: not decided as long as a variable is not bound
            return common
        }

        val notFrozen = if (common.mutability == TypeMutability.IMMUTABLE) common.withMutability(TypeMutability.READONLY) else common
        if (notFrozen.mayBeToken) {
            return notFrozen
        }

        val mutability = if (notFrozen.mutability == TypeMutability.IMMUTABLE) TypeMutability.READONLY else notFrozen.mutability
        val any = common.context.swCtx.any
            .getBoundReferenceAssertNoTypeParameters(common.span ?: Span.UNKNOWN)
            .withMutability(mutability)
        return if (common.isNullable) NullableTypeReference(any) else any
    }
}
