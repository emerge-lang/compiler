package compiler.compiler.binding.type

import compiler.compiler.binding.type.ExpectedSubtyping.mayBeToken

/**
 * The subtyping relation as `TypeSpaceTests` expects it from the frontend. This is a separate implementation that
 * follows the rules of the language as directly as possible, ignoring performance, and doesn't use any frontend code.
 * It only answers where the rules below clearly decide; [isSubtypeOf] returns `null` otherwise.
 *
 * The rules:
 * * mutability: `own` is assignable to every mutability, every mutability is assignable to `read`, and each
 *   mutability to itself ([Mutability.fits])
 * * `Nothing` is a subtype of every type, regardless of the mutabilities
 * * nullability: only nullable types take `null`. `P` is nullable if its bound is, `P!` never is
 * * classes and interfaces: as declared, with the type arguments of the supertype as written in the declaration
 * * type arguments: exact type arguments must be the same type; `out` allows subtypes, `in` allows supertypes; `*`
 *   is the same as `out Any?`
 * * type parameters: `m P` is a subtype of `n P` if m fits n. A type parameter is a subtype of everything its bound
 *   is a subtype of. Apart from the type parameter itself and those bounded by it, only `Nothing` is a subtype of a
 *   type parameter.
 * * intersections: a type is a subtype of an intersection if it is a subtype of every component; an intersection is
 *   a subtype of a type if any of its components is. All components get the combined mutability of all of them
 *   ([Mutability.meet]), and if any component is non-nullable, all are.
 * * unions: a union is a subtype of a type if all of its components are; a type that is not a union is a subtype
 *   of a union if it is a subtype of any of its components. `A | B?` is `A | B` plus `null`.
 * * tokens: a type that may be a token is never a subtype of a type that cannot be one ([mayBeToken])
 *
 * Intersections where these rules are not enough are not decided ([isDecidable]): those with a class or `Nothing`
 * among the components, with a token and a non-token, with both a `const` and a `mut` or `own` component, or with
 * two components that share a parameterized supertype. Such an intersection may have no values at all, or be a
 * subtype of a type that none of its components is a subtype of.
 */
internal object ExpectedSubtyping {
    /** Thrown where the rules cannot decide; [isSubtypeOf] returns `null` then. */
    private object Undecided : RuntimeException() {
        private fun readResolve(): Any = Undecided
        override fun fillInStackTrace(): Throwable = this
    }

    /**
     * @return whether [a] is expected to be a subtype of [b], `null` if these rules can't tell
     */
    fun isSubtypeOf(a: SpaceType, b: SpaceType): Boolean? {
        if (!isDecidable(a) || !isDecidable(b)) {
            return null
        }
        return try {
            isSubtypeOf(a, b, 16)
        } catch (_: Undecided) {
            null
        }
    }

    /**
     * Whether a value of [type] may be a token or hold one; see [compiler.binding.type.BoundTypeReference.mayBeToken].
     */
    fun mayBeToken(type: SpaceType): Boolean = mayBeToken(type, 8)

    /** maxDepth limits the recursion through the bounds of type parameters, which can be cyclic: F : Ord<in F>.
     * Where it runs out, isSubtypeOf gives up with Undecided and mayBeToken assumes the worst
     */
    private fun mayBeToken(type: SpaceType, maxDepth: Int): Boolean = when (type) {
        is Named -> when {
            type.mutability == Mutability.CONST -> false
            else -> when (Declarations.bases.getValue(type.name).token) {
                Declarations.Token.IS, Declarations.Token.EITHER -> true
                Declarations.Token.NOT -> type.arguments.any { arg ->
                    when (arg) {
                        TypeArgument.Wildcard -> true
                        is TypeArgument.Specific -> arg.variance == Variance.IN || mayBeToken(arg.type, maxDepth)
                    }
                }
            }
        }
        is Parameter -> type.mutability != Mutability.CONST && (maxDepth == 0 || mayBeToken(TypeSpace.effectiveBound(type), maxDepth - 1))
        is Nullable -> mayBeToken(type.nested, maxDepth)
        is Intersection -> type.components.all { mayBeToken(it, maxDepth) }
        is Union -> type.components.any { mayBeToken(it, maxDepth) }
    }

    /** Whether the rules of [ExpectedSubtyping] are enough for [type], see there. */
    fun isDecidable(type: SpaceType): Boolean = when (type) {
        is Named -> type.arguments.all { it !is TypeArgument.Specific || isDecidable(it.type) }
        is Parameter -> true
        is Nullable -> isDecidable(type.nested)
        is Intersection -> {
            val componentsWithoutQuestionMark = type.components.map { if (it is Nullable) it.nested else it }
            val named = componentsWithoutQuestionMark.filterIsInstance<Named>()
            val mutabilities = type.components.map(::givenMutability).toSet()
            val tokens = named.count { Declarations.bases.getValue(it.name).token == Declarations.Token.IS }
            val parameterizedReached = componentsWithoutQuestionMark.flatMap { parameterizedBasesOf(it, 8).distinct() }
            type.components.all(::isDecidable)
                && named.none { Declarations.bases.getValue(it.name).isClass }
                && (tokens == 0 || type.components.all { mayBeToken(it) })
                && !(Mutability.CONST in mutabilities && (Mutability.MUT in mutabilities || Mutability.OWN in mutabilities))
                && parameterizedReached.size == parameterizedReached.distinct().size
        }
        is Union -> type.components.all(::isDecidable)
    }

    private fun parameterizedBasesOf(type: SpaceType, maxDepth: Int): List<String> = when (type) {
        is Named -> listOfNotNull(type.name.takeIf { type.arguments.isNotEmpty() }) +
            Declarations.directSupertypes(type.name).flatMap { parameterizedBasesOf(it, maxDepth) }
        is Parameter -> if (maxDepth == 0) emptyList() else parameterizedBasesOf(Declarations.bounds.getValue(type.name), maxDepth - 1)
        is Nullable -> parameterizedBasesOf(type.nested, maxDepth)
        is Intersection -> type.components.flatMap { parameterizedBasesOf(it, maxDepth) }
        is Union -> error("a union cannot be a component of an intersection")
    }

    private fun isNullableBound(parameter: String, maxDepth: Int = 8): Boolean = when (val bound = Declarations.bounds.getValue(parameter)) {
        is Nullable -> true
        is Parameter -> maxDepth > 0 && !bound.narrowed && isNullableBound(bound.name, maxDepth - 1)
        else -> false
    }

    private fun isNeverNull(component: SpaceType): Boolean = when (component) {
        is Named -> true
        is Parameter -> component.narrowed || !isNullableBound(component.name)
        is Nullable -> false
        is Intersection -> component.components.any(::isNeverNull)
        is Union -> error("a union cannot be a component of an intersection")
    }

    private fun givenMutability(component: SpaceType): Mutability = when (component) {
        is Named -> component.mutability
        is Parameter -> component.mutability ?: Mutability.READ
        is Nullable -> givenMutability(component.nested)
        is Intersection -> component.components.map(::givenMutability).reduce(Mutability::meet)
        is Union -> error("a union cannot be a component of an intersection")
    }

    /**
     * @return the components of [type] if it is an intersection, each with the mutability and nullability of the
     * whole intersection; otherwise just [type]
     */
    private fun componentsOf(type: SpaceType): List<SpaceType> {
        if (type !is Intersection) {
            return listOf(type)
        }
        val mutability = givenMutability(type)
        val neverNull = isNeverNull(type)
        return type.components.map { component ->
            val withMutability = if (mutability == Mutability.READ) component else TypeSpace.withMutability(component, mutability)
            if (neverNull) TypeSpace.nonNull(withMutability) else withMutability
        }
    }

    private fun isSubtypeOf(a: SpaceType, b: SpaceType, maxDepth: Int): Boolean {
        if (maxDepth == 0) {
            throw Undecided
        }
        if (a is Nullable && a.nested is Union) {
            return a.nested.components.all { isSubtypeOf(TypeSpace.nullable(it), b, maxDepth) }
        }
        if (a is Union) {
            return a.components.all { isSubtypeOf(it, b, maxDepth) }
        }
        if (b is Nullable && b.nested is Union) {
            return isSubtypeOf(TypeSpace.nonNull(a), b.nested, maxDepth)
        }
        if (b is Union) {
            return b.components.any { isSubtypeOf(a, it, maxDepth) }
        }

        val mayBeToken = mayBeToken(a)
        val componentsOfA = componentsOf(a)
        return componentsOf(b).all { target -> componentsOfA.any { isComponentSubtypeOf(it, target, mayBeToken, maxDepth) } }
    }

    /**
     * Like [isSubtypeOf], for types that are neither intersections nor unions.
     * @param mayBeToken whether the value that [a] is a component of may be a token
     */
    private fun isComponentSubtypeOf(a: SpaceType, b: SpaceType, mayBeToken: Boolean, maxDepth: Int): Boolean {
        if (maxDepth == 0) {
            throw Undecided
        }
        check(a !is Intersection && b !is Intersection && a !is Union && b !is Union)
        return when (b) {
            is Nullable -> isComponentSubtypeOf(TypeSpace.nonNull(a), b.nested, mayBeToken, maxDepth)
            is Parameter -> when (a) {
                is Nullable -> false
                is Parameter -> if (a.name == b.name) {
                    (a.mutability ?: Mutability.READ).fits(b.mutability ?: Mutability.READ)
                        && (a.narrowed || !b.narrowed || !isNullableBound(b.name))
                        && !(mayBeToken && !mayBeToken(b))
                } else {
                    componentsOf(TypeSpace.effectiveBound(a)).any { isComponentSubtypeOf(it, b, mayBeToken, maxDepth - 1) }
                }
                is Named -> a.name == "Nothing"
                is Intersection, is Union -> error("unreachable")
            }
            is Named -> when (a) {
                is Nullable -> false
                is Parameter -> componentsOf(TypeSpace.effectiveBound(a)).any { isComponentSubtypeOf(it, b, mayBeToken, maxDepth - 1) }
                is Named -> when {
                    a.name == "Nothing" -> true
                    !a.mutability.fits(b.mutability) -> false
                    !Declarations.inherits(a.name, b.name) -> false
                    else -> {
                        val asSupertype = supertypeAt(a, b.name) ?: throw Undecided
                        b.arguments.zip(asSupertype.arguments).all { (target, source) -> isArgumentWithin(source, target, maxDepth - 1) }
                            && !(mayBeToken && !mayBeToken(b))
                    }
                }
                is Intersection, is Union -> error("unreachable")
            }
            is Intersection, is Union -> error("unreachable")
        }
    }

    /** Whether a reference with the type argument [source] is assignable to one with [target] in its place. */
    private fun isArgumentWithin(source: TypeArgument, target: TypeArgument, maxDepth: Int): Boolean {
        val s = source as? TypeArgument.Specific ?: TypeArgument.Specific(Variance.OUT, Declarations.top)
        val t = target as? TypeArgument.Specific ?: TypeArgument.Specific(Variance.OUT, Declarations.top)
        return when (t.variance) {
            Variance.EXACT -> s.variance == Variance.EXACT && isSubtypeOf(s.type, t.type, maxDepth) && isSubtypeOf(t.type, s.type, maxDepth)
            Variance.OUT -> when (s.variance) {
                Variance.EXACT, Variance.OUT -> isSubtypeOf(s.type, t.type, maxDepth)
                Variance.IN -> isSubtypeOf(Declarations.top, t.type, maxDepth)
            }
            Variance.IN -> when (s.variance) {
                Variance.EXACT, Variance.IN -> isSubtypeOf(t.type, s.type, maxDepth)
                Variance.OUT -> isSubtypeOf(t.type, Declarations.bottom, maxDepth)
            }
        }
    }

    /**
     * E.g. `mut Nest<A>` as `Seq` is `mut Seq<Box<A>>`.
     * @return [type] as the supertype with the base type [base], keeping the mutability of [type]. `null` if
     * [type] isn't a subtype of [base], or if the type arguments cannot be determined
     */
    fun supertypeAt(type: Named, base: String): Named? {
        if (type.name == base) {
            return type
        }
        if (!Declarations.inherits(type.name, base)) {
            return null
        }
        val bindings = Declarations.bases.getValue(type.name).parameters.zip(type.arguments).toMap()
        for (direct in Declarations.directSupertypes(type.name)) {
            if (!Declarations.inherits(direct.name, base)) {
                continue
            }
            val instantiated = substitute(direct, bindings) ?: return null
            return supertypeAt(instantiated.copy(mutability = type.mutability), base)
        }
        return null
    }

    /** Whether [type] mentions a type parameter that [bindings] binds to a variant type argument or `*`. */
    private fun mentionsVariantlyBound(type: SpaceType, bindings: Map<String, TypeArgument>): Boolean = when (type) {
        is Parameter -> bindings[type.name].let { it != null && (it !is TypeArgument.Specific || it.variance != Variance.EXACT) }
        is Named -> type.arguments.any { it is TypeArgument.Specific && mentionsVariantlyBound(it.type, bindings) }
        is Nullable -> mentionsVariantlyBound(type.nested, bindings)
        is Intersection -> type.components.any { mentionsVariantlyBound(it, bindings) }
        is Union -> type.components.any { mentionsVariantlyBound(it, bindings) }
    }

    /**
     * Replaces the type parameters in a supertype declaration with the type arguments of the subtype.
     *
     * The supertypes in [Declarations] only have exact type arguments. If a type parameter is nested in one of them
     * and bound to a variant type argument, the result can only be an upper bound, so the surrounding type argument
     * becomes `out`: `Nest<out A>` is a `Seq<out Box<out A>>`.
     * @return `null` if the declaration has type arguments this cannot substitute in
     */
    private fun substitute(type: Named, bindings: Map<String, TypeArgument>): Named? {
        val arguments = type.arguments.map { arg ->
            check(arg is TypeArgument.Specific && arg.variance == Variance.EXACT)
            when (val inner = arg.type) {
                is Parameter -> bindings.getValue(inner.name)
                is Named -> TypeArgument.Specific(
                    if (mentionsVariantlyBound(inner, bindings)) Variance.OUT else Variance.EXACT,
                    substitute(inner, bindings) ?: return null,
                )
                else -> return null
            }
        }
        return type.copy(arguments = arguments)
    }
}
