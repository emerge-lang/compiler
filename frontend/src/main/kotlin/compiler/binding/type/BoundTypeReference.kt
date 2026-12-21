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

package compiler.binding.type

import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.BoundMemberFunction
import compiler.binding.BoundOverloadSet
import compiler.binding.BoundParameter
import compiler.binding.SemanticallyAnalyzable
import compiler.binding.basetype.BoundBaseType
import compiler.binding.basetype.BoundBaseTypeMemberVariable
import compiler.binding.context.CTContext
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.lexer.Span
import compiler.util.twoElementPermutationsUnordered
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import java.util.*

sealed interface BoundTypeReference {
    /** the context in which this reference exists / was bound */
    val context: CTContext

    val isNullable: Boolean

    /** todo: refactor into .toSimpleString(): String */
    val simpleName: String?

    val mutability: TypeMutability

    /**
     * The mutability values of this type are assigned as: [mutability], except for objects of a const class
     * ([BoundBaseType.isConst]), which nothing can mutate; they fit references of any mutability.
     */
    val assignmentMutability: TypeMutability get() = mutability

    /**
     * Whether this is a type of objects that are const by themselves (see [BoundBaseType.isConst]): references to
     * them are immutable whatever mutability they are written with, and are as good as any for assigning.
     */
    val isOfConstClass: Boolean
        get() = mutability == TypeMutability.IMMUTABLE && assignmentMutability == TypeMutability.OWN

    val span: Span?

    /**
     * Whether this type is a subtype of `read Nothing`
     */
    val isNonNullableNothing: Boolean

    /**
     * The [BoundBaseType] this type is referring to, as concrete as possible.
     */
    val baseTypeOfLowerBound: BoundBaseType

    /**
     * True if `this` is an [ErroneousType] or whether any subcomponents of this type
     * are [isPartiallyUnresolved].
     */
    val isPartiallyUnresolved: Boolean

    /**
     * Whether this type mentions a [TypeVariable], also in the bounds of the [GenericTypeReference]s in it.
     */
    val mentionsTypeVariables: Boolean

    /**
     * Whether this type mentions the [TypeVariable] of [parameter].
     */
    fun mentionsTypeVariable(parameter: BoundTypeParameter): Boolean

    /**
     * Whether this type mentions [parameter], as a [GenericTypeReference].
     */
    fun mentionsTypeParameter(parameter: BoundTypeParameter): Boolean

    /**
     * Whether this type mentions any type parameter, as a [GenericTypeReference].
     */
    val mentionsTypeParameters: Boolean

    /**
     * Whether a reference of this type is a `read` one, whatever the type parameters in it are bound to. A mutability
     * on a type parameter is met with that of the type argument: both `T` and `read T` are `mut` references for a `mut`
     * type argument.
     */
    val isReadInAllInstantiations: Boolean

    /**
     * Whether this type is a [GenericTypeReference], or an intersection with one; nullability aside.
     */
    val isOrIntersectsGenericTypeReference: Boolean

    /**
     * Whether a value of this type may be a token ([BoundBaseType.isToken]), or hold one. It cannot where
     * * the type is `const`, as a token is never frozen;
     * * its base type is no token ([BoundBaseType.isNonToken]) and neither is any of its type arguments, at any
     *   depth: a `Box<SystemClock>` may hold a token, though `Box` is no token class.
     *
     * A value of a type that may be a token is not assignable to a type that cannot be one, and does not become
     * `const`.
     */
    val mayBeToken: Boolean get() = mayBeTokenUnless(emptySet())

    /**
     * [mayBeToken], taking the given type parameters to never be bound to a token type.
     */
    fun mayBeTokenUnless(nonTokenParameters: Collection<BoundTypeParameter>): Boolean

    /**
     * True if this type is an [ErroneousType] directly or any of its arguments [isErroneous]
     */
    val isErroneous: Boolean

    /**
     * @return this type, with the given mutability if it doesn't explicitly have one. Also applied to type arguments,
     * though type arguments will never get [TypeMutability.OWN] and instead will get [TypeMutability.READONLY].
     */
    fun defaultMutabilityTo(mutability: TypeMutability?): BoundTypeReference

    /**
     * @return this type with the given [mutability], defaulting ([defaultMutabilityTo])
     * the mutability of type arguments to the given mutability.
     */
    fun withMutability(mutability: TypeMutability?): BoundTypeReference

    /**
     * @return this type but [mutability] is the result of [TypeMutability.union] of the
     * existing mutability and the given one. Type parameters will be defaulted ([defaultMutabilityTo])
     * to the resulting mutability.
     */
    fun withMutabilityUnionedWith(mutability: TypeMutability?): BoundTypeReference

    /**
     * @return this type but [limitToMutability] is the result of [TypeMutability.limitedTo] of the
     * existing mutability and the given one. Type parameters will also be modified with [withMutabilityLimitedTo].
     */
    fun withMutabilityLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference

    /**
     * `^m` written in the place of the mutability (`^m Foo`): the [GenericTypeReference] of a mutability parameter
     * ([BoundTypeParameter.isMutabilityParameter]), or the [TypeVariable] of one while it is being inferred. `null`
     * where a mutability is given, or defaulted.
     */
    val mutabilityParameter: BoundTypeReference? get() = null

    /** @return this type with the mutability parameter [parameter] in the place of its mutability, see [mutabilityParameter] */
    fun withMutabilityParameter(parameter: BoundTypeReference): BoundTypeReference = this

    /**
     * Of a mutability parameter, or of a carrier (see [mutabilityCarrier]): the mutability it stands for, or the
     * parameter if that is a mutability parameter. Equal for all the forms of the same one.
     */
    val mutabilityDenoted: MutabilityDenotation get() = mutabilityParameter?.mutabilityDenoted ?: MutabilityDenotation.Concrete(mutability)

    /**
     * As the type of a slot: whether the object in it is referred to rather than owned, see
     * [compiler.ast.type.SlotOwnership]; e.g. a parameter of type `T` with `T` bound to `ref mut Box`
     */
    val isReferredInSlot: Boolean get() = false

    /**
     * The mutability this carries (see [mutabilityCarrier]), `null` if it stands for a mutability parameter instead:
     * neither a reference to a mutability parameter nor a carrier of one carries a mutability of its own.
     */
    val carriedMutability: TypeMutability? get() = (mutabilityDenoted as? MutabilityDenotation.Concrete)?.mutability

    /**
     * This type as read through a reference that has the mutability [carrier] carries (see [mutabilityCarrier]): like
     * [limitedAsTypeArgument], and also for a mutability parameter: a mut object read through a `^m` reference is `^m`.
     * What a slot refers to ([compiler.ast.type.SlotOwnership.REF]) keeps its mutability.
     */
    fun limitedThrough(carrier: BoundTypeReference): BoundTypeReference =
        if (carrier.mutabilityParameter == null) withMutabilityLimitedTo(carrier.mutability) else this

    /**
     * @return this type with the references to the type parameters [parameters] limited [limitedThrough] [carrier]:
     * what a function gives back from the type arguments of its receiver has no more mutability than the receiver
     */
    fun withParametersLimitedThrough(parameters: Set<BoundTypeParameter>, carrier: BoundTypeReference): BoundTypeReference = this

    /**
     * Whether every value of this type is `const`, and so is everything reachable from it through its type arguments.
     * A type parameter is deeply const if its bound is.
     * @param mayBeRead whether to consider this type `const` when its mutability is `read`
     * @param typeArgumentsMayBeRead whether to consider type arguments `const` when their mutability is `read`
     */
    fun isDeeplyConst(mayBeRead: Boolean = false, typeArgumentsMayBeRead: Boolean = false): Boolean = false

    /**
     * Whether an object of this type can hold exclusively `const` values, so that anything that can flow into it
     * is `const`; objects of const classes, and arrays of elements that are const throughout.
     */
    fun holdsOnlyConst(): Boolean = false

    /**
     * Whether values of this type may be tokens by their base types alone, whatever the type arguments are. Tokens are
     * never frozen, so what they consist of needn't be isolated. A type that may only be a token because of a type
     * argument, e.g. `Box<T>`, is not: `T` may well be bound to something that is no token.
     */
    fun isTokenByBaseType(): Boolean = false

    /**
     * Whether nothing can be changed through a reference of this type, whatever it is instantiated with: it is `read` or
     * `const`, and so is what its type arguments let reach, except for `in` type arguments, through which nothing can be
     * read. Through a `read Array<mut Box>`, the boxes can be changed.
     */
    val cannotChangeThrough: Boolean get() = false

    /**
     * Objects don't know the mutability of the references they hold, so a check at runtime cannot tell an
     * `Array<mut Foo>` from an `Array<read Foo>`: a type check or cast can only produce `read` type arguments, or ones
     * of const classes, which are `const` anyway.
     * @return the first type argument of this type, at any depth, that is neither; a type parameter is left to the
     * check at runtime, and nothing is read through an `in` type argument
     */
    fun firstTypeArgumentNotCheckableAtRuntime(): BoundTypeReference? = null

    /**
     * @return this type, with what is reachable through its type arguments limited to [limitToMutability] as well (see
     * [limitedAsTypeArgument]): through a `read` reference, nothing at all can be changed. The mutability of this type
     * itself stays as it is.
     */
    fun withTypeArgumentsLimitedTo(limitToMutability: TypeMutability?): BoundTypeReference = this

    /**
     * @return this type as a type argument reached through a reference of [limitToMutability]:
     * [withMutabilityLimitedTo] and [withTypeArgumentsLimitedTo]. A type parameter stays as it is: what it is bound
     * to is visible where the reference is, see [compiler.binding.type.cannotChangeThrough].
     */
    fun limitedAsTypeArgument(limitToMutability: TypeMutability?): BoundTypeReference =
        withTypeArgumentsLimitedTo(limitToMutability).withMutabilityLimitedTo(limitToMutability)

    /**
     * @return this type but [isNullable] is according to the nullability given for this invocation. If that is
     * [TypeReference.Nullability.UNSPECIFIED], the existing value will be reused.
     */
    fun withCombinedNullability(nullability: TypeReference.Nullability): BoundTypeReference

    /**
     * Validates the type reference. Must be invoked after [SemanticallyAnalyzable.semanticAnalysisPhase1].
     */
    fun validate(forUsage: TypeUseSite, diagnosis: Diagnosis)

    /**
     * Determines whether a value of type `this` can be assigned to a variable
     * of type [targetType].
     * @param assignmentLocation Will be used in the returned [Diagnostic]
     * @return `null` if the assignment is allowed, a diagnostic of severity [Diagnostic.Severity.ERROR] describing the
     * problem with the assignment in case it is not possible
     */
    fun evaluateAssignabilityTo(targetType: BoundTypeReference, assignmentLocation: Span): Diagnostic? {
        val unification = targetType.unify(this, assignmentLocation, TypeUnification.EMPTY)
        return unification.diagnostics.firstOrNull { it.severity >= Diagnostic.Severity.ERROR }
    }

    /**
     * Finds the "greatest common denominator" of this type and the [other] type.
     * This method is associative:
     * * `a.closestCommonSupertypeWith(b) == b.closestCommonSupertypeWith(a)`
     * * `a.closestCommonSupertypeWith(b).closestCommonSupertypeWith(c) == b.closestCommonSupertypeWith(c).closestCommonSupertypeWith(a)`
     */
    fun closestCommonSupertypeWith(other: BoundTypeReference): BoundTypeReference {
        return TokenRule.keepInCommonSupertype(this, other, closestCommonSupertypeIgnoringTokens(other))
    }

    /**
     * [closestCommonSupertypeWith], but for what [TokenRule.keepInCommonSupertype] adds to it. Implementations
     * call [closestCommonSupertypeWith] where they go on with other types.
     */
    fun closestCommonSupertypeIgnoringTokens(other: BoundTypeReference): BoundTypeReference

    /**
     * @return a possible directly declared member variable of the type. Does not look for extension variables.
     */
    fun findMemberVariable(name: String): Set<BoundBaseTypeMemberVariable> = emptySet()

    fun findMemberFunction(name: String): Collection<BoundOverloadSet<BoundMemberFunction>> = emptySet()

    /**
     * @return a recursive copy of this type where all [GenericTypeReference]s that reference one of the [variables]
     * are wrapped in a [TypeVariable] instance. This makes the resulting type subject to inferring generic types
     * in a call to [unify].
     */
    fun withTypeVariables(variables: Collection<BoundTypeParameter>): BoundTypeReference

    /**
     * Asserts that `assigneeType` is identical to or a subtype of `this`. Fills [TypeUnification.bindings]
     * with necessary values for type variables and fills [TypeUnification.diagnostics] with details about why
     * the assertion doesn't hold.
     *
     * Used to derive information about generic types in concrete situations, so e.g.:
     *
     *     class S<T> {
     *       prop: T
     *     }
     *
     *     val myS: S<out Any> = S::<S32>(2) // here, unify is used to determine that S<32> is assignable to S<out Any>
     *
     * This is achieved by the mechanism of unification that is copied from prolog (or logic programming in general):
     *
     * let `this` be `S<T>`
     * let `assigneeType` be `S<Int>`
     *
     * Then the two `S` will match, and the type arguments will be aligned with each other, associating the
     * `T` type parameter with the `Int` type argument: the result is `mapOf(T to Int)`
     *
     * Note that the names on both sides are kept isolated from each other. E.g. we might have another class `F<T>`:
     *
     *     class F<T> {
     *       someS: S<T>
     *     }
     *
     * here, the `T` from the declaration in `F` is distinct from the `T in the declaration of `S`. Say we obtained
     * a value not known more concretely of the type `S<T>` as declared in `F`:
     *
     *      fun foo<T>(f: F<T>) -> T = f.someS
     *
     * Then, when analyzing this expression:
     *
     * `foo<Int>(myF).prop`, one has to unify `S<T>` with `S<T>` with the two Ts being distinct. To handle this correctly,
     * this method works with [IdentityHashMap] on the `T`s.
     *
     * If two disjoint ([isDisjointWith]) types are to be unified the final type will remain with the first-come-first-serve
     * type and a [ValueNotAssignableDiagnostic] will be added to the [TypeUnification].
     *
     * The [Diagnostic]s added to [carry] will refer to `this` as the type being assigned to (member variable, function
     * parameter, ...) and [assigneeType] as the type of the value being assigned.
     *
     * @param assignmentLocation Used to properly locate errors, also for forwarding to [evaluateAssignabilityTo]
     * @param carry When multiple types have to be found at the same time (a function invocation with more than one parameter),
     *              one can carry the context/result between the unifications).
     */
    fun unify(assigneeType: BoundTypeReference, assignmentLocation: Span, carry: TypeUnification): TypeUnification

    /**
     * Replaces [TypeVariable] in this type with their bindings from [context].
     * This does **not** replace [GenericTypeReference], use [instantiateAllParameters] for that!
     */
    fun instantiateFreeVariables(context: TypeUnification): BoundTypeReference = this

    /**
     * Adds the generic type information from [context] to this type, e.g.:
     *
     * * `this`: `Int`
     * * `contextTypes`: _any value_
     * * result: `Int`
     *
     *
     * * `this`: `T`
     * * `contextTypes`: T => `Boolean`
     * * result: `Boolean`
     *
     *
     * * `this`: `Array<E>`
     * * `contextTypes`: E => `Int`
     * * result: `Array<Int>`
     *
     *
     * * `this`: `T`
     * * `contextTypes`: E => `Int`
     * * result: `T`
     *
     * @param context the type of the parent context, e.g. `Array<Int>`
     */
    fun instantiateAllParameters(context: TypeUnification): BoundTypeReference

    /**
     * @return whether both types refer to the same base type or generic type parameter
     */
    fun hasSameBaseTypeAs(other: BoundTypeReference): Boolean

    fun isDisjointWith(other: BoundTypeReference): Boolean {
        return !(this isAssignableTo other) && !(other isAssignableTo this)
    }

    /**
     * The classes that values of this type can be instances of at runtime, where the compiler can know all of them.
     * Only valid from semantic analysis phase 2 on: that's when the supertypes of all base types are known.
     */
    fun possibleRuntimeTypes(): PossibleRuntimeTypes = PossibleRuntimeTypes.Open("the compiler cannot know all the subtypes of `$this`")

    /**
     * Whether checking a value of the type [typeOfValue] against [this] takes no more than the base type of the object:
     * [this] is a type without type arguments that is not nullable, any reference of [typeOfValue] is of a mutability
     * that fits, and no token can get forgotten. Then the check allocates nothing, see
     * `emerge.core.reflection.isInstanceOf`. And it succeeds for all objects whose class is a subtype of the base type
     * of [this].
     */
    fun subtypeCheckWithRequiresOnlyBaseType(typeOfValue: BoundTypeReference?): Boolean = false

    /**
     * For parameterized types contains the bindings already resulting from that parameterization
     * in the [TypeUnification.left] part:
     *
     * given a `class S<T>` [BoundBaseTypeDefinition] and a `S<Int>` [BoundTypeReference], returns
     * `T => Int` in [TypeUnification.left]
     */
    val inherentTypeBindings: TypeUnification

    fun asAstReference(): TypeReference

    /**
     * Adds all [BoundBaseType]s mentioned in this type to [into].
     */
    fun collectBaseTypes(into: MutableSet<BoundBaseType>)

    fun toBackendIr(): IrType

    companion object {
        /**
         * in contexts that support it (e.g. variable declarations), referencing a type with this name
         * will not actually try to resolve that type, but rather lead to that type being inferred.
         */
        const val NAME_REQUESTING_TYPE_INFERENCE = "_"

        /**
         * A mutability parameter is bound to a type that carries a mutability: `Any` with that mutability, or with
         * another mutability parameter. `own` binds as `mut`: the parameter stands for the mutability of a reference
         * that the code using it keeps, and an own value given to it isn't handed over.
         * @return the carrier of the mutability of [type]
         */
        fun mutabilityCarrier(context: CTContext, type: BoundTypeReference): BoundTypeReference {
            val any = RootResolvedTypeReference(context, TypeMutability.READONLY, context.swCtx.any, null)
            type.mutabilityParameter?.let { return any.withMutabilityParameter(it) }
            return any.withMutability(type.mutability.let { if (it == TypeMutability.OWN) TypeMutability.MUTABLE else it })
        }

        /**
         * @param instantiatedParameter what a mutability parameter is instantiated with: a carrier, or a reference to
         * a mutability parameter
         * @return the carrier of that, see [mutabilityCarrier]
         */
        fun asMutabilityCarrier(context: CTContext, instantiatedParameter: BoundTypeReference): BoundTypeReference {
            if (instantiatedParameter is GenericTypeReference || instantiatedParameter is TypeVariable) {
                return RootResolvedTypeReference(context, TypeMutability.READONLY, context.swCtx.any, null).withMutabilityParameter(instantiatedParameter)
            }
            return instantiatedParameter
        }

        /** @return the carrier of [mutability], see [mutabilityCarrier] */
        fun mutabilityCarrier(context: CTContext, mutability: TypeMutability): BoundTypeReference {
            return RootResolvedTypeReference(context, if (mutability == TypeMutability.OWN) TypeMutability.MUTABLE else mutability, context.swCtx.any, null)
        }
    }
}

fun List<BoundParameter>.nonDisjointPairs(): Sequence<Pair<BoundParameter, BoundParameter>> {
    /*
    this has approximately O(2n²) performance; not good. Maye it can be improved by implementing
    closestCommonSupertypeOf(List<BoundTypeReference>) and using it here. Thats pretty complex to do
    soll i'll do it if i can confirm that the overloading semantics based on this are actually good/what i want.
    */
    return this
        .filter { it.typeAtDeclarationTime != null }
        .twoElementPermutationsUnordered()
        .filterNot { (a, b) -> a.typeAtDeclarationTime!!.isDisjointWith(b.typeAtDeclarationTime!!) }
}

infix fun BoundTypeReference.isAssignableTo(other: BoundTypeReference): Boolean {
    return evaluateAssignabilityTo(other, Span.UNKNOWN) == null
}