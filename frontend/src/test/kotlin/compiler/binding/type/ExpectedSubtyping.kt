package compiler.compiler.binding.type

import compiler.compiler.binding.type.ExpectedSubtyping.mayBeToken


/**
 * Whether a type is to be below another, decided from what the types are made of and from nothing of the frontend:
 * the answer `TypeSpaceTests` expects of it. It is written for reading, not for speed, and it only answers where the
 * rules below settle the matter; [below] is null elsewhere.
 *
 * The rules:
 * * mutability: `own` fits every mutability, every mutability fits `read`, and each fits itself ([Mut.fits])
 * * `Nothing` is below every type that is not nullable, whatever mutability is written on either
 * * null: only a type that says `?` takes it; `P` may be null where its bound is nullable, `P!` never is
 * * classes and interfaces: as declared, with the type arguments of the supertype as the declaration writes them
 * * type arguments: exact ones have to be the same type; `out` takes subtypes, `in` supertypes; `*` is `out Any?`
 * * type parameters: `m P` is below `n P` where m fits n; any other type is above a parameter where it is above
 *   its bound; only `Nothing` is below a parameter other than the parameter itself and those bounded by it
 * * intersections: a type is below an intersection where it is below every component; an intersection is below a
 *   type where a component is. Its components share the mutabilities of all ([Mut.meet]), and none is nullable
 *   where one is not
 * * unions: a union is below a type where every component is; a type that is no union is below a union where it
 *   is below a component. `A | B?` takes null besides what `A | B` takes
 * * tokens: what may be a token is not below what cannot be one ([mayBeToken])
 *
 * Not decided ([isDecidable]): intersections with a class or `Nothing` among the components, with a token and
 * something that is none, with a `const` component and a `mut` or `own` one, or with two components that lead to the same
 * parameterized type. There, an intersection may have no values, or be below a type that none of its components
 * is below.
 */
internal object ExpectedSubtyping {
    private object Undecided : RuntimeException() {
        private fun readResolve(): Any = Undecided
        override fun fillInStackTrace(): Throwable = this
    }

    fun below(a: Ty, b: Ty): Boolean? {
        if (!isDecidable(a) || !isDecidable(b)) {
            return null
        }
        return try {
            isBelow(a, b, 16)
        } catch (_: Undecided) {
            null
        }
    }

    fun mayBeToken(type: Ty): Boolean = mayBeToken(type, 8)

    private fun mayBeToken(type: Ty, fuel: Int): Boolean = when (type) {
        is Named -> when {
            type.mut == Mut.CONST -> false
            else -> when (Declarations.bases.getValue(type.name).token) {
                Declarations.Token.IS, Declarations.Token.EITHER -> true
                Declarations.Token.NOT -> type.args.any { arg ->
                    when (arg) {
                        Arg.Star -> true
                        is Arg.Of -> arg.variance == Variance.IN || mayBeToken(arg.type, fuel)
                    }
                }
            }
        }
        is Param -> type.mut != Mut.CONST && (fuel == 0 || mayBeToken(TypeSpace.effectiveBound(type), fuel - 1))
        is Nullable -> mayBeToken(type.of, fuel)
        is Inter -> type.components.all { mayBeToken(it, fuel) }
        is Union -> type.components.any { mayBeToken(it, fuel) }
    }

    fun isDecidable(type: Ty): Boolean = when (type) {
        is Named -> type.args.all { it !is Arg.Of || isDecidable(it.type) }
        is Param -> true
        is Nullable -> isDecidable(type.of)
        is Inter -> {
            val cores = type.components.map { if (it is Nullable) it.of else it }
            val named = cores.filterIsInstance<Named>()
            val mutabilities = type.components.map(::givenMutability).toSet()
            val tokens = named.count { Declarations.bases.getValue(it.name).token == Declarations.Token.IS }
            val parameterizedReached = cores.flatMap { parameterizedBasesOf(it, 8).distinct() }
            type.components.all(::isDecidable)
                && named.none { Declarations.bases.getValue(it.name).isClass }
                && (tokens == 0 || type.components.all { mayBeToken(it) })
                && !(Mut.CONST in mutabilities && (Mut.MUT in mutabilities || Mut.OWN in mutabilities))
                && parameterizedReached.size == parameterizedReached.distinct().size
        }
        is Union -> type.components.all(::isDecidable)
    }

    private fun parameterizedBasesOf(type: Ty, fuel: Int): List<String> = when (type) {
        is Named -> listOfNotNull(type.name.takeIf { type.args.isNotEmpty() }) +
            Declarations.directSupertypes(type.name).flatMap { parameterizedBasesOf(it, fuel) }
        is Param -> if (fuel == 0) emptyList() else parameterizedBasesOf(Declarations.bounds.getValue(type.name), fuel - 1)
        is Nullable -> parameterizedBasesOf(type.of, fuel)
        is Inter -> type.components.flatMap { parameterizedBasesOf(it, fuel) }
        is Union -> error("an intersection holds no union")
    }

    private fun isNullableBound(parameter: String, fuel: Int = 8): Boolean = when (val bound = Declarations.bounds.getValue(parameter)) {
        is Nullable -> true
        is Param -> fuel > 0 && !bound.narrowed && isNullableBound(bound.name, fuel - 1)
        else -> false
    }

    private fun isNeverNull(component: Ty): Boolean = when (component) {
        is Named -> true
        is Param -> component.narrowed || !isNullableBound(component.name)
        is Nullable -> false
        is Inter -> component.components.any(::isNeverNull)
        is Union -> error("an intersection holds no union")
    }

    private fun givenMutability(component: Ty): Mut = when (component) {
        is Named -> component.mut
        is Param -> component.mut ?: Mut.READ
        is Nullable -> givenMutability(component.of)
        is Inter -> component.components.map(::givenMutability).reduce(Mut::meet)
        is Union -> error("an intersection holds no union")
    }

    /** the components of the type, as being components of the same intersection makes them */
    private fun componentsOf(type: Ty): List<Ty> {
        if (type !is Inter) {
            return listOf(type)
        }
        val mutability = givenMutability(type)
        val neverNull = isNeverNull(type)
        return type.components.map { component ->
            val withMutability = if (mutability == Mut.READ) component else TypeSpace.withMutability(component, mutability)
            if (neverNull) TypeSpace.nonNull(withMutability) else withMutability
        }
    }

    private fun isBelow(a: Ty, b: Ty, fuel: Int): Boolean {
        if (fuel == 0) {
            throw Undecided
        }
        if (a is Nullable && a.of is Union) {
            return a.of.components.all { isBelow(TypeSpace.nullable(it), b, fuel) }
        }
        if (a is Union) {
            return a.components.all { isBelow(it, b, fuel) }
        }
        if (b is Nullable && b.of is Union) {
            return isBelow(TypeSpace.nonNull(a), b.of, fuel)
        }
        if (b is Union) {
            return b.components.any { isBelow(a, it, fuel) }
        }

        val mayBeToken = mayBeToken(a)
        val componentsOfA = componentsOf(a)
        return componentsOf(b).all { target -> componentsOfA.any { isComponentBelow(it, target, mayBeToken, fuel) } }
    }

    /**
     * @param mayBeToken of the whole value [a] is a component of
     */
    private fun isComponentBelow(a: Ty, b: Ty, mayBeToken: Boolean, fuel: Int): Boolean {
        if (fuel == 0) {
            throw Undecided
        }
        check(a !is Inter && b !is Inter && a !is Union && b !is Union)
        return when (b) {
            is Nullable -> isComponentBelow(TypeSpace.nonNull(a), b.of, mayBeToken, fuel)
            is Param -> when (a) {
                is Nullable -> false
                is Param -> if (a.name == b.name) {
                    (a.mut ?: Mut.READ).fits(b.mut ?: Mut.READ)
                        && (a.narrowed || !b.narrowed || !isNullableBound(b.name))
                        && !(mayBeToken && !mayBeToken(b))
                } else {
                    componentsOf(TypeSpace.effectiveBound(a)).any { isComponentBelow(it, b, mayBeToken, fuel - 1) }
                }
                is Named -> a.name == "Nothing"
                is Inter, is Union -> error("unreachable")
            }
            is Named -> when (a) {
                is Nullable -> false
                is Param -> componentsOf(TypeSpace.effectiveBound(a)).any { isComponentBelow(it, b, mayBeToken, fuel - 1) }
                is Named -> when {
                    a.name == "Nothing" -> true
                    !a.mut.fits(b.mut) -> false
                    !Declarations.inherits(a.name, b.name) -> false
                    else -> {
                        val asSupertype = supertypeAt(a, b.name) ?: throw Undecided
                        b.args.zip(asSupertype.args).all { (target, source) -> isArgumentWithin(source, target, fuel - 1) }
                            && !(mayBeToken && !mayBeToken(b))
                    }
                }
                is Inter, is Union -> error("unreachable")
            }
            is Inter, is Union -> error("unreachable")
        }
    }

    private fun isArgumentWithin(source: Arg, target: Arg, fuel: Int): Boolean {
        val s = source as? Arg.Of ?: Arg.Of(Variance.OUT, Declarations.top)
        val t = target as? Arg.Of ?: Arg.Of(Variance.OUT, Declarations.top)
        return when (t.variance) {
            Variance.EXACT -> s.variance == Variance.EXACT && isBelow(s.type, t.type, fuel) && isBelow(t.type, s.type, fuel)
            Variance.OUT -> when (s.variance) {
                Variance.EXACT, Variance.OUT -> isBelow(s.type, t.type, fuel)
                Variance.IN -> isBelow(Declarations.top, t.type, fuel)
            }
            Variance.IN -> when (s.variance) {
                Variance.EXACT, Variance.IN -> isBelow(t.type, s.type, fuel)
                Variance.OUT -> isBelow(t.type, Declarations.bottom, fuel)
            }
        }
    }

    /**
     * @return [type] as the base type [base] it inherits from, with the mutability of [type]; null where the type
     * arguments of [type] leave that open, or where it doesn't inherit from [base]
     */
    fun supertypeAt(type: Named, base: String): Named? {
        if (type.name == base) {
            return type
        }
        if (!Declarations.inherits(type.name, base)) {
            return null
        }
        val bindings = Declarations.bases.getValue(type.name).parameters.zip(type.args).toMap()
        for (direct in Declarations.directSupertypes(type.name)) {
            if (!Declarations.inherits(direct.name, base)) {
                continue
            }
            val instantiated = substitute(direct, bindings) ?: return null
            return supertypeAt(instantiated.copy(mut = type.mut), base)
        }
        return null
    }

    private fun mentionsVariantlyBound(type: Ty, bindings: Map<String, Arg>): Boolean = when (type) {
        is Param -> bindings[type.name].let { it != null && (it !is Arg.Of || it.variance != Variance.EXACT) }
        is Named -> type.args.any { it is Arg.Of && mentionsVariantlyBound(it.type, bindings) }
        is Nullable -> mentionsVariantlyBound(type.of, bindings)
        is Inter -> type.components.any { mentionsVariantlyBound(it, bindings) }
        is Union -> type.components.any { mentionsVariantlyBound(it, bindings) }
    }

    /**
     * A supertype as a declaration writes it, with the type arguments of the subtype for its parameters. The
     * declarations of [Declarations] write them as exact type arguments, bare or within one; where such a type
     * mentions a parameter that isn't bound exactly, all that is known of it is an upper bound: `Nest<out A>` is a
     * `Seq<out Box<out A>>`.
     */
    private fun substitute(type: Named, bindings: Map<String, Arg>): Named? {
        val args = type.args.map { arg ->
            check(arg is Arg.Of && arg.variance == Variance.EXACT)
            when (val inner = arg.type) {
                is Param -> bindings.getValue(inner.name)
                is Named -> Arg.Of(
                    if (mentionsVariantlyBound(inner, bindings)) Variance.OUT else Variance.EXACT,
                    substitute(inner, bindings) ?: return null,
                )
                else -> return null
            }
        }
        return type.copy(args = args)
    }
}
