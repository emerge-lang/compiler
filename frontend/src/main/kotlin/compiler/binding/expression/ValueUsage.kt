package compiler.binding.expression

import compiler.ast.VariableOwnership
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.context.SoftwareContext
import compiler.binding.type.BoundTypeReference
import compiler.lexer.Span

/**
 * Describes how the evaluation result of an [BoundExpression] is used, e.g. "stored into a local variable",
 * "passed to function XYZ ..."
 */
interface ValueUsage {
    /**
     * the type with which the using side refers to the value. Can be `null` if the type cannot be statically
     * determined.
     */
    val usedAsType: BoundTypeReference?

    val usedWithMutability: TypeMutability get() = usedAsType?.mutability ?: TypeMutability.READONLY

    /**
     * Whether the using side refers to the value through a `read` reference for certain. It doesn't if [usedAsType]
     * is a type parameter, as that can be bound to a type of any mutability.
     */
    val isUsedAsReadReference: Boolean get() = usedAsType?.isReadInAllInstantiations ?: true

    /**
     * [usedWithMutability], for deciding which other references may exist at the same time
     * ([TypeMutability.mayBeAliasedWith]): a reference of a type parameter can turn out to be `mut` or `const`, so it
     * is as demanding as an `own` one, which only tolerates `read` references.
     */
    val usedWithMutabilityForAliasing: TypeMutability get() {
        val mutability = usedWithMutability
        return if (mutability == TypeMutability.READONLY && !isUsedAsReadReference) TypeMutability.OWN else mutability
    }

    /**
     * ownership semantics of how the value is used. E.g. assigning to an object member definitely is
     * [VariableOwnership.CAPTURED].
     */
    val usageOwnership: VariableOwnership

    /**
     * Whether the using side creates a reference to the value. If not, the value is only read from, right when the
     * usage happens (e.g. reading a member variable out of it), so it only needs to be alive at that moment.
     */
    val createsReference: Boolean get() = true

    /**
     * Whether the usage is an argument to an invocation: a [VariableOwnership.CAPTURED] usage then only takes the value
     * over once the invoked function is called, which is after all the arguments have been evaluated.
     */
    val isInvocationArgument: Boolean get() = false

    /**
     * Whether the value becomes part of an `own` object graph that has to stay isolated. Capturing an `own` value then
     * ends its lifetime even if the capturing reference is [isUsedAsReadReference]: the graph would otherwise
     * reference an object that can still be changed from outside.
     */
    val capturesIntoIsolatedGraph: Boolean get() = false

    /**
     * Whether the using side refers to the value through a `read` reference for certain, through which nothing can
     * be changed at all (see [compiler.binding.type.canChangeThrough]): not so for a `read Array<mut Box>`, through
     * which the boxes can be changed.
     */
    val isHarmlessReadReference: Boolean get() = isUsedAsReadReference && usedAsType?.canChangeThrough != true

    /**
     * Whether using an `own` value like this freezes it: the using side refers to it as `const`, and may hold on to it
     * that way, so it must not change any more. Not so for a value derived from it, e.g. a member variable read from
     * it, which is only `const` if the member variable is.
     */
    val freezes: Boolean get() = createsReference && usedWithMutabilityForAliasing == TypeMutability.IMMUTABLE

    /**
     * Whether the using side may modify the value, as opposed to only passing on a `mut` reference to it.
     */
    val modifiesValue: Boolean get() = usedWithMutability.isMutable

    /**
     * Whether the value leaves the function that is being executed: then a part of an `own` object graph local to
     * that function may be captured, as the graph ends with the function; see [escapesOwnObjectGraph].
     */
    val leavesFunction: Boolean get() = false

    /**
     * Where the usage happens
     */
    val span: Span

    /**
     * @return a [ValueUsage] identical to `this`, except that [usedAsType] has been transformed using [mapper].
     */
    fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage

    fun describeForDiagnostic(descriptionOfUsedValue: String): String

    companion object {
        fun deriveFromAndThen(
            deriveUsingType: BoundTypeReference?,
            deriveWithOwnership: VariableOwnership,
            andThen: ValueUsage
        ): ValueUsage {
            return if (andThen is DeriveFromAndThenValueUsage) {
                if (andThen.usedAsType == deriveUsingType && andThen.usageOwnership == deriveWithOwnership) {
                    andThen
                } else {
                    DeriveFromAndThenValueUsage(andThen.andThenUsage, deriveUsingType, deriveWithOwnership)
                }
            } else {
                DeriveFromAndThenValueUsage(andThen, deriveUsingType, deriveWithOwnership)
            }
        }
    }
}

data class CreateReferenceValueUsage(
    override val usedAsType: BoundTypeReference?,
    val referenceCreatedAt: Span,
    override val usageOwnership: VariableOwnership,
    override val isInvocationArgument: Boolean = false,
    override val capturesIntoIsolatedGraph: Boolean = false,
    /**
     * Set if the value is an argument to this invocation and the invoked function doesn't declare the parameter as `mut`.
     * [usedAsType] can still be `mut`, for a parameter like `^m Foo` or `T`; but the function cannot modify the value
     * by itself then, only the code using the result of the invocation can.
     */
    val modifiesOnlyThroughResultOf: BoundInvocationExpression? = null,
) : ValueUsage {
    override val span = referenceCreatedAt
    override val modifiesValue get() = super.modifiesValue && modifiesOnlyThroughResultOf?.isResultModified != false

    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        if (usedAsType == null) {
            return this
        }
        return copy(usedAsType = mapper(usedAsType))
    }

    override fun describeForDiagnostic(descriptionOfUsedValue: String): String {
        val mutabilityPart = when (val it = usedAsType?.mutability?.toString()) {
            null -> ""
            else -> "$it "
        }
        return "creating a ${mutabilityPart}reference to $descriptionOfUsedValue"
    }
}

class ReturnValueFromFunctionUsage(
    returnAsType: BoundTypeReference?,
    returnActionAt: Span,
) : ValueUsage {
    override val leavesFunction get() = true
    override val usedAsType = returnAsType
    override val usageOwnership = VariableOwnership.CAPTURED
    override val span = returnActionAt
    override fun describeForDiagnostic(descriptionOfUsedValue: String): String {
        return "returning $descriptionOfUsedValue"
    }

    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        if (usedAsType == null) {
            return this
        }

        return ReturnValueFromFunctionUsage(mapper(usedAsType), span)
    }
}

class ThrowValueUsage(
    thrownAsType: BoundTypeReference?,
    thrownAt: Span,
) : ValueUsage {
    override val usedAsType = thrownAsType
    override val usageOwnership = VariableOwnership.CAPTURED
    override val span = thrownAt
    override fun describeForDiagnostic(descriptionOfUsedValue: String): String {
        return "throwing $descriptionOfUsedValue"
    }

    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        if (usedAsType == null) {
            return this
        }

        return ThrowValueUsage(mapper(usedAsType), span)
    }
}

class MixinValueUsage(
    mixedInAsType: BoundTypeReference?,
    mixedInAt: Span,
) : ValueUsage {
    override val usedAsType = mixedInAsType
    override val span = mixedInAt
    override val usageOwnership = VariableOwnership.CAPTURED
    override fun describeForDiagnostic(descriptionOfUsedValue: String): String {
        return "mixing in $descriptionOfUsedValue"
    }

    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        if (usedAsType == null) {
            return this
        }

        return MixinValueUsage(mapper(usedAsType), span)
    }
}

class TypeCheckValueUsage private constructor(
    override val usedAsType: BoundTypeReference,
    override val span: Span,
) : ValueUsage {
    constructor(softwareContext: SoftwareContext, span: Span) : this(
        softwareContext.any.getBoundReferenceAssertNoTypeParameters(span)
            .withMutability(TypeMutability.READONLY)
            .withCombinedNullability(TypeReference.Nullability.NULLABLE),
        span,
    )

    override val usageOwnership = VariableOwnership.BORROWED

    override fun describeForDiagnostic(descriptionOfUsedValue: String) = "reflecting the type of $descriptionOfUsedValue"

    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        return TypeCheckValueUsage(mapper(usedAsType), span)
    }
}

data class DeriveFromAndThenValueUsage(
    val andThenUsage: ValueUsage,
    override val usedAsType: BoundTypeReference?,
    override val usageOwnership: VariableOwnership,
) : ValueUsage {
    override val span: Span = andThenUsage.span
    override val isInvocationArgument get() = andThenUsage.isInvocationArgument
    override val modifiesValue get() = super.modifiesValue && andThenUsage.modifiesValue

    // a member variable read from the value is only const if the member variable is; the value itself isn't frozen
    override val freezes get() = false
    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage {
        if (usedAsType == null) {
            return this
        }

        return copy(usedAsType = mapper(usedAsType))
    }

    override fun describeForDiagnostic(descriptionOfUsedValue: String): String {
        return andThenUsage.describeForDiagnostic("a value derived from $descriptionOfUsedValue")
    }
}

/**
 * The value is used without any reference to it ever being created _anywhere_. This is the case e.g. for
 * object traversal: the object being traversed is used, and needs to be available/alive, but isn't borrowed or
 * captured in any way.
 */
data class TransientValueUsage(
    override val span: Span
) : ValueUsage {
    // currently, this is identical to IrrelevantValueUsage; though, a difference might be needed in some cases
    // to distinguish between the two different use cases of the two objects
    override val usedAsType: BoundTypeReference? = null
    override val usageOwnership = VariableOwnership.BORROWED
    override val createsReference = false
    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage = this
    override fun describeForDiagnostic(descriptionOfUsedValue: String) = "transient usage of $descriptionOfUsedValue"
}

/**
 * Used in situations where the usage of a value cannot be determined. This object should behave in a way so that
 * it doesn't trigger any Diagnostics.
 */
object IrrelevantValueUsage : ValueUsage {
    override val usedAsType: BoundTypeReference? = null
    override val usageOwnership: VariableOwnership = VariableOwnership.BORROWED
    override val span = Span.UNKNOWN
    override fun mapType(mapper: (BoundTypeReference) -> BoundTypeReference): ValueUsage = this
    override fun describeForDiagnostic(descriptionOfUsedValue: String): String = "unclassified usage of $descriptionOfUsedValue"
}