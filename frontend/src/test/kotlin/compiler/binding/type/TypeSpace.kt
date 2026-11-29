package compiler.compiler.binding.type

import compiler.binding.type.BoundTypeReference
import kotlin.random.Random

internal enum class Mutability(val keyword: String) {
    READ("read"), MUT("mut"), CONST("const"), OWN("own");

    /** Whether a reference of this mutability is assignable to one of [target] mutability. */
    infix fun fits(target: Mutability): Boolean = this == target || this == OWN || target == READ

    /** The mutability of a value that is of both mutabilities, e.g. for the components of an intersection. */
    infix fun meet(other: Mutability): Mutability = when {
        this == other -> this
        this == READ -> other
        other == READ -> this
        else -> OWN
    }
}

internal enum class Variance(val prefix: String) { EXACT(""), IN("in "), OUT("out ") }

internal sealed interface TypeArgument {
    val source: String

    data class Specific(val variance: Variance, val type: SpaceType) : TypeArgument {
        override val source get() = variance.prefix + type.source
    }

    data object Wildcard : TypeArgument {
        override val source get() = "*"
    }
}

/**
 * A type as it is written in source code inside of `Ctx` of [TypeGrid]. This is intentionally independent of the
 * frontend's [BoundTypeReference], so that [ExpectedSubtyping] can compute the expected results without relying on
 * any frontend logic.
 */
internal sealed interface SpaceType {
    /** this type as emerge source code */
    val source: String
}

/** A reference to a class or an interface, including `Any` and `Nothing`. */
internal data class Named(val mutability: Mutability, val name: String, val arguments: List<TypeArgument> = emptyList()) : SpaceType {
    override val source: String
        get() = (if (mutability == Mutability.READ) "" else mutability.keyword + " ") + name +
            if (arguments.isEmpty()) "" else arguments.joinToString(prefix = "<", postfix = ">") { it.source }
}

/**
 * A reference to a type parameter of `Ctx`.
 * @param mutability `null` if the reference doesn't declare one
 * @param narrowed whether the reference is written with `!`, e.g. `P!`
 */
internal data class Parameter(val mutability: Mutability?, val name: String, val narrowed: Boolean = false) : SpaceType {
    override val source: String
        get() = (mutability?.let { it.keyword + " " } ?: "") + name + if (narrowed) "!" else ""
}

/**
 * [nested] is a [Named], a [Parameter] or a [Union]; nullable intersections are written as an [Intersection] of
 * nullable components.
 *
 * Source code cannot write a `?` on a union as a whole. Instead, a union is nullable if any of its components is
 * written with a `?`: `A | B?` and `A | B? & C?` are nullable, `A | B & C?` is not (`B & C?` is not nullable). So
 * [source] puts the `?` on the last component that [TypeSpace.canBeWrittenNullable].
 */
internal data class Nullable(val nested: SpaceType) : SpaceType {
    override val source: String
        get() {
            if (nested !is Union) {
                return nested.source + "?"
            }
            val nullableComponent = nested.components.indexOfLast(TypeSpace::canBeWrittenNullable)
            check(nullableComponent >= 0) { "no component of ${nested.source} can be written with a ?" }
            return nested.components
                .mapIndexed { index, component -> if (index == nullableComponent) TypeSpace.nullable(component) else component }
                .joinToString(" | ") { it.source }
        }
}

/** `A & B`. None of the [components] is an intersection or a union itself. */
internal data class Intersection(val components: List<SpaceType>) : SpaceType {
    override val source get() = components.joinToString(" & ") { it.source }
}

/**
 * `A | B`. None of the [components] is a union itself, and none is [Nullable]: a nullable union is modeled as
 * `Nullable(Union(...))`, see [Nullable]. `&` binds tighter than `|`, so a component may be an [Intersection].
 */
internal data class Union(val components: List<SpaceType>) : SpaceType {
    override val source get() = components.joinToString(" | ") { it.source }
}

/**
 * The declarations from [TypeGrid.moduleSource], written down by hand so that [ExpectedSubtyping] and [TypeSpace]
 * don't depend on the frontend. `TypeSpaceTests` verifies that this matches what the frontend makes of the module.
 */
internal object Declarations {
    enum class Token {
        /** a token type */
        IS,

        /** a subtype of `NonToken` */
        NOT,

        /** neither, so values may or may not be tokens */
        EITHER,
    }

    class Base(
        val name: String,
        /** true for classes (including `Nothing`), false for interfaces */
        val isClass: Boolean,
        val token: Token,
        val parameters: List<String> = emptyList(),
        /** the supertypes as declared; they refer to the [parameters] using [Parameter] */
        val supertypes: List<Named> = emptyList(),
    )

    private fun ref(name: String, vararg arguments: SpaceType) = Named(Mutability.READ, name, arguments.map { TypeArgument.Specific(Variance.EXACT, it) })
    private fun param(name: String) = Parameter(null, name)

    val bases: Map<String, Base> = listOf(
        Base("Any", isClass = false, Token.EITHER),
        Base("Nothing", isClass = true, Token.NOT),
        Base("NonToken", isClass = false, Token.NOT),
        Base("A", isClass = false, Token.EITHER),
        Base("B", isClass = false, Token.EITHER),
        Base("C", isClass = false, Token.EITHER, supertypes = listOf(ref("A"))),
        Base("D", isClass = false, Token.EITHER, supertypes = listOf(ref("C"), ref("B"))),
        Base("Ord", isClass = false, Token.EITHER, listOf("T")),
        Base("N", isClass = true, Token.NOT, supertypes = listOf(ref("Ord", ref("N")))),
        Base("M", isClass = true, Token.NOT, supertypes = listOf(ref("Ord", ref("A")), ref("A"))),
        Base("Box", isClass = true, Token.NOT, listOf("E")),
        Base("Duo", isClass = false, Token.EITHER, listOf("K", "V")),
        Base("Seq", isClass = false, Token.EITHER, listOf("E")),
        Base("IntSeq", isClass = true, Token.NOT, supertypes = listOf(ref("Seq", ref("A")))),
        Base("Nest", isClass = true, Token.NOT, listOf("E"), listOf(ref("Seq", ref("Box", param("E"))))),
        Base("Swap", isClass = true, Token.NOT, listOf("K", "V"), listOf(ref("Duo", param("V"), param("K")))),
        Base("Tok", isClass = false, Token.IS),
        Base("Clk", isClass = true, Token.IS, supertypes = listOf(ref("Tok"), ref("A"))),
        Base("Shp", isClass = false, Token.NOT, supertypes = listOf(ref("NonToken"))),
        Base("Pl", isClass = true, Token.NOT, supertypes = listOf(ref("Shp"), ref("A"))),
    ).associateBy { it.name }

    /** the bounds of the type parameters of `Ctx` */
    val bounds: Map<String, SpaceType> = mapOf(
        "P" to Nullable(ref("Any")),
        "Q" to ref("A"),
        "R" to Nullable(ref("A")),
        "F" to Named(Mutability.READ, "Ord", listOf(TypeArgument.Specific(Variance.IN, param("F")))),
        "S" to Named(Mutability.READ, "Seq", listOf(TypeArgument.Specific(Variance.OUT, param("P")))),
        "T" to Intersection(listOf(ref("A"), ref("B"))),
        "U" to param("R"),
    )

    val top: SpaceType = Nullable(ref("Any"))
    val bottom: SpaceType = Named(Mutability.OWN, "Nothing")

    /**
     * @return the direct supertypes of the base type [name], including the implicit ones: `Any`, and `NonToken`
     * for classes that are not tokens
     */
    fun directSupertypes(name: String): List<Named> {
        val base = bases.getValue(name)
        return when (name) {
            "Any" -> emptyList()
            "Nothing" -> emptyList()
            else -> base.supertypes +
                listOfNotNull(ref("NonToken").takeIf { base.isClass && base.token == Token.NOT }) +
                ref("Any")
        }
    }

    /** @return whether the base type [sub] is the same as or a subtype of the base type [sup], ignoring type arguments */
    fun inherits(sub: String, sup: String): Boolean =
        sub == sup || sub == "Nothing" || directSupertypes(sub).any { inherits(it.name, sup) }
}

/**
 * A generated set of types over the declarations of [TypeGrid], to test the type system with many more types than
 * [TypeGrid] lists by hand. It consists of
 * * all the [leaves]: every base type without type parameters and every type parameter of `Ctx`, in every
 *   mutability, nullable and not
 * * the [families]: parameterized types over a few related type arguments
 * * a random sample of parameterized types, intersections and unions of size [sampleSize]. The [seed] makes this
 *   reproducible.
 *
 * Two random types are seldom subtypes of each other. So the space also includes the [widenings] of all leaves and
 * of some of the sampled types, and the components of each sampled union. These pairs are recorded in [widened].
 *
 * These are not generated, [TypeGrid] has some of them:
 * * `Dep`, `Slf` and `H`: the type arguments would have to conform to the bounds of their type parameters
 * * `own` type arguments, except `own Nothing`
 * * `const` references to tokens: these are not valid in source code
 * * type parameters with a union as their bound. [TypeGrid.instantiations] binds some type parameters to unions,
 *   though.
 */
internal class TypeSpace(seed: Long, sampleSize: Int) {
    private val random = Random(seed)

    private val leafNames = Declarations.bases.values.filter { it.parameters.isEmpty() }.map { it.name }
    private val genericNames = Declarations.bases.values.filter { it.parameters.isNotEmpty() }.map { it.name }
    private val parameterNames = Declarations.bounds.keys.toList()

    private fun mutabilitiesOf(name: String) =
        if (Declarations.bases.getValue(name).token == Declarations.Token.IS) Mutability.entries - Mutability.CONST else Mutability.entries

    val leaves: List<SpaceType> = buildList {
        for (name in leafNames) {
            for (mutability in mutabilitiesOf(name)) {
                add(Named(mutability, name))
                add(Nullable(Named(mutability, name)))
            }
        }
        for (name in parameterNames) {
            for (mutability in listOf(null) + Mutability.entries) {
                add(Parameter(mutability, name))
                add(Parameter(mutability, name, narrowed = true))
                add(Nullable(Parameter(mutability, name)))
            }
        }
    }

    private fun <T> List<T>.pick(): T = this[random.nextInt(size)]

    private fun leaf(): SpaceType = leaves.pick()

    private fun generic(depth: Int): SpaceType {
        val base = Declarations.bases.getValue(genericNames.pick())
        val arguments = base.parameters.map {
            if (random.nextInt(10) == 0) TypeArgument.Wildcard else TypeArgument.Specific(Variance.entries.pick(), asArgument(type(depth - 1)))
        }
        val named = Named(Mutability.entries.pick(), base.name, arguments)
        return if (random.nextInt(5) == 0) Nullable(named) else named
    }

    private fun intersection(depth: Int): SpaceType {
        // ExpectedSubtyping cannot decide on intersections with classes, so most of them are left out
        val ofAnything = random.nextInt(4) == 0
        val mutability = Mutability.entries.pick()
        val components = List(2 + random.nextInt(2)) {
            val component = if (random.nextInt(4) == 0 && depth > 0) generic(depth) else leaf()
            val isToken = generateSequence(component) { (it as? Nullable)?.nested }.last()
                .let { it is Named && Declarations.bases.getValue(it.name).token == Declarations.Token.IS }
            when {
                ofAnything -> component
                // const tokens cannot be written in source code
                random.nextBoolean() || (isToken && mutability == Mutability.CONST) -> withMutability(component, Mutability.READ)
                else -> withMutability(component, mutability)
            }
        }
            .filter { ofAnything || !isClass(it) }
            .distinctBy { it.source }
        return when (components.size) {
            0 -> leaf()
            1 -> components.single()
            else -> Intersection(components)
        }
    }

    private fun isClass(type: SpaceType): Boolean = when (type) {
        is Named -> Declarations.bases.getValue(type.name).isClass
        is Nullable -> isClass(type.nested)
        else -> false
    }

    private fun union(depth: Int): SpaceType {
        val components = List(2 + random.nextInt(2)) {
            when (random.nextInt(20)) {
                in 0..11 -> leaf()
                in 12..16 -> if (depth > 0) generic(depth) else leaf()
                else -> intersection(depth)
            }
        }
        val union = unionOf(components.map(::withoutQuestionMark))
        return if (union is Union && canBeWrittenNullable(union) && random.nextInt(5) == 0) Nullable(union) else union
    }

    private fun type(depth: Int): SpaceType = when {
        depth == 0 -> leaf()
        else -> when (random.nextInt(20)) {
            in 0..5 -> leaf()
            in 6..13 -> generic(depth)
            in 14..16 -> intersection(depth)
            else -> union(depth - 1)
        }
    }

    /**
     * Every parameterized type with a few closely related type arguments and every variance, e.g. `Box<A>`,
     * `Box<out C>`, `Box<in A | B>`. Many of these are subtypes of one another, which is rare among random types.
     */
    val families: List<SpaceType> = buildList {
        val a = Named(Mutability.READ, "A")
        val b = Named(Mutability.READ, "B")
        val c = Named(Mutability.READ, "C")
        val arguments = listOf(
            a, c, Named(Mutability.MUT, "A"), Nullable(a), Named(Mutability.OWN, "Nothing"),
            Union(listOf(a, b)), Union(listOf(c, b)), Union(listOf(a, c)),
        )
        for (base in Declarations.bases.values.filter { it.parameters.size == 1 }) {
            for (argument in arguments) {
                for (variance in Variance.entries) {
                    add(Named(Mutability.READ, base.name, listOf(TypeArgument.Specific(variance, argument))))
                }
            }
        }
        for (base in Declarations.bases.values.filter { it.parameters.size == 2 }) {
            for ((first, second) in listOf(a to c, c to a)) {
                add(Named(Mutability.READ, base.name, listOf(TypeArgument.Specific(Variance.EXACT, first), TypeArgument.Specific(Variance.EXACT, second))))
                add(Named(Mutability.READ, base.name, listOf(TypeArgument.Specific(Variance.OUT, first), TypeArgument.Specific(Variance.IN, second))))
            }
        }
    }

    /** all types of the space in the order they were generated, without duplicates */
    val types: List<SpaceType>

    /**
     * Pairs of [types] where the first is a subtype of the second by construction, e.g. `mut A` and `A`.
     * See [widenings].
     */
    val widened: List<Pair<SpaceType, SpaceType>>

    init {
        val all = LinkedHashMap<String, SpaceType>()
        val edges = mutableListOf<Pair<SpaceType, SpaceType>>()
        leaves.forEach { all.putIfAbsent(it.source, it) }
        families.forEach { all.putIfAbsent(it.source, it) }
        val nFixed = all.size
        var attempts = 0
        while (all.size < nFixed + sampleSize && attempts++ < sampleSize * 20) {
            val sampled = when (random.nextInt(20)) {
                in 0..9 -> generic(1 + random.nextInt(2))
                in 10..13 -> intersection(1)
                in 14..17 -> union(random.nextInt(2))
                else -> generic(3)
            }
            if (all.putIfAbsent(sampled.source, sampled) != null) {
                continue
            }
            val unionOfSampled = if (sampled is Nullable) sampled.nested else sampled
            if (unionOfSampled is Union) {
                for (component in unionOfSampled.components) {
                    all.putIfAbsent(component.source, component)
                    edges.add(component to sampled)
                }
            }
            if (random.nextInt(3) == 0) {
                for (widening in widenings(sampled).shuffled(random).take(2)) {
                    all.putIfAbsent(widening.source, widening)
                    edges.add(sampled to widening)
                }
            }
        }
        for (leaf in leaves) {
            for (widening in widenings(leaf)) {
                all.putIfAbsent(widening.source, widening)
                edges.add(leaf to widening)
            }
        }
        types = all.values.toList()
        widened = edges
    }

    companion object {
        /** @return [type] such that it is valid as a type argument: `own` is replaced by `mut`, except on `own Nothing` */
        fun asArgument(type: SpaceType): SpaceType = when (type) {
            is Named -> if (type.mutability == Mutability.OWN && type.name != "Nothing") type.copy(mutability = Mutability.MUT) else type
            is Parameter -> if (type.mutability == Mutability.OWN) type.copy(mutability = Mutability.MUT) else type
            is Nullable -> Nullable(asArgument(type.nested))
            is Intersection -> Intersection(type.components.map(::asArgument))
            is Union -> Union(type.components.map(::asArgument))
        }

        fun withMutability(type: SpaceType, mutability: Mutability): SpaceType = when (type) {
            is Named -> type.copy(mutability = mutability)
            is Parameter -> type.copy(mutability = mutability)
            is Nullable -> Nullable(withMutability(type.nested, mutability))
            is Intersection -> Intersection(type.components.map { withMutability(it, mutability) })
            is Union -> Union(type.components.map { withMutability(it, mutability) })
        }

        /** @return [type] without `null` as a value; on type parameters, that is the `!` */
        fun nonNull(type: SpaceType): SpaceType = when (type) {
            is Named -> type
            is Parameter -> type.copy(narrowed = true)
            is Nullable -> nonNull(type.nested)
            is Intersection -> Intersection(type.components.map(::nonNull))
            is Union -> Union(type.components.map(::nonNull))
        }

        /**
         * @return [type] with all the `?` removed. Unlike [nonNull], this keeps type parameters with a nullable bound
         * nullable.
         */
        fun withoutQuestionMark(type: SpaceType): SpaceType = when (type) {
            is Named, is Parameter -> type
            is Nullable -> withoutQuestionMark(type.nested)
            is Intersection -> Intersection(type.components.map(::withoutQuestionMark))
            is Union -> Union(type.components.map(::withoutQuestionMark))
        }

        /** Whether a nullable variant of [type] can be written in source code; `P!?` is not valid, for example. */
        fun canBeWrittenNullable(type: SpaceType): Boolean = when (type) {
            is Named, is Nullable -> true
            is Parameter -> !type.narrowed
            is Intersection -> type.components.all(::canBeWrittenNullable)
            is Union -> type.components.any(::canBeWrittenNullable)
        }

        /**
         * @param components must not be [Nullable]
         * @return the union of [components], with nested unions flattened and duplicates removed. If only one
         * component remains, that component.
         */
        fun unionOf(components: List<SpaceType>): SpaceType {
            val flat = components.flatMap { if (it is Union) it.components else listOf(it) }.distinctBy { it.source }
            return flat.singleOrNull() ?: Union(flat)
        }

        /** @return the bound of [param], with the mutability and the `!` of the reference applied, e.g. `mut A` for `mut Q` */
        fun effectiveBound(param: Parameter): SpaceType {
            var bound = Declarations.bounds.getValue(param.name)
            if (param.mutability != null) {
                bound = withMutability(bound, param.mutability)
            }
            if (param.narrowed) {
                bound = nonNull(bound)
            }
            return bound
        }

        /**
         * @return supertypes of [type] that are one simple step away from it, e.g. for `mut Box<A>`:
         * `read Box<A>`, `mut Box<A>?`, `mut Box<out A>`, `mut Box<*>`. The other steps are: a declared supertype,
         * the bound of a type parameter, an intersection with one component less and a union with one component
         * widened.
         *
         * These follow from the language rules alone, nothing is taken from the frontend. `TypeSpaceTests` checks
         * that the frontend agrees.
         */
        fun widenings(type: SpaceType): List<SpaceType> = when (type) {
            is Named -> buildList {
                if (type.mutability != Mutability.READ) add(type.copy(mutability = Mutability.READ))
                if (type.mutability == Mutability.OWN) {
                    add(type.copy(mutability = Mutability.MUT))
                    if (!ExpectedSubtyping.mayBeToken(type) && Declarations.bases.getValue(type.name).token != Declarations.Token.IS) {
                        add(type.copy(mutability = Mutability.CONST))
                    }
                }
                add(Nullable(type))
                if (type.name != "Nothing") {
                    for (supertype in Declarations.directSupertypes(type.name)) {
                        if (supertype.name == "NonToken" && ExpectedSubtyping.mayBeToken(type)) continue
                        ExpectedSubtyping.supertypeAt(type, supertype.name)?.let(::add)
                    }
                }
                type.arguments.forEachIndexed { index, arg ->
                    fun with(replacement: TypeArgument) = type.copy(arguments = type.arguments.toMutableList().also { it[index] = replacement })
                    if (arg is TypeArgument.Specific) {
                        add(with(TypeArgument.Wildcard))
                        when (arg.variance) {
                            Variance.EXACT -> {
                                add(with(TypeArgument.Specific(Variance.OUT, arg.type)))
                                add(with(TypeArgument.Specific(Variance.IN, arg.type)))
                            }
                            Variance.OUT -> widenings(arg.type).forEach { add(with(TypeArgument.Specific(Variance.OUT, asArgument(it)))) }
                            Variance.IN -> {}
                        }
                    }
                }
            }
            is Parameter -> buildList {
                if (type.mutability != null) add(type.copy(mutability = null))
                if (type.mutability == Mutability.OWN) add(type.copy(mutability = Mutability.MUT))
                if (type.narrowed) add(type.copy(narrowed = false))
                add(Nullable(type.copy(narrowed = false)))
                add(effectiveBound(type))
            }
            is Nullable -> widenings(type.nested).map { if (it is Nullable) it else nullable(it) }
            is Intersection -> type.components.indices.map { dropped ->
                val rest = type.components.filterIndexed { index, _ -> index != dropped }
                rest.singleOrNull() ?: Intersection(rest)
            }
            is Union -> buildList {
                if (canBeWrittenNullable(type)) add(Nullable(type))
                type.components.forEachIndexed { index, component ->
                    widenings(component)
                        .filter { it == withoutQuestionMark(it) }
                        .forEach { wider -> add(unionOf(type.components.toMutableList().also { it[index] = wider })) }
                }
            }
        }

        /** @return [type], plus `null` as a value */
        fun nullable(type: SpaceType): SpaceType = when (type) {
            is Named -> Nullable(type)
            is Parameter -> Nullable(type.copy(narrowed = false))
            is Nullable -> type
            is Intersection -> Intersection(type.components.map(::nullable))
            is Union -> Nullable(type)
        }

        /**
         * @return types that are structurally smaller than [type], e.g. `Box<out A>`, `mut Box<A>` and `A` for
         * `mut Box<out A>`.
         * Used by [reducePair].
         */
        fun simplifications(type: SpaceType): List<SpaceType> = when (type) {
            is Named -> buildList {
                if (type.mutability != Mutability.READ) add(type.copy(mutability = Mutability.READ))
                type.arguments.forEachIndexed { index, arg ->
                    fun with(replacement: TypeArgument) = type.copy(arguments = type.arguments.toMutableList().also { it[index] = replacement })
                    if (arg is TypeArgument.Specific) {
                        add(arg.type)
                        if (arg.variance != Variance.EXACT) add(with(TypeArgument.Specific(Variance.EXACT, arg.type)))
                        simplifications(arg.type).forEach { add(with(TypeArgument.Specific(arg.variance, it))) }
                    } else {
                        add(with(TypeArgument.Specific(Variance.OUT, Declarations.top)))
                    }
                }
            }
            is Parameter -> buildList {
                if (type.mutability != null) add(type.copy(mutability = null))
                if (type.narrowed) add(type.copy(narrowed = false))
            }
            is Nullable -> listOf(type.nested) + simplifications(type.nested).filter { it is Named || it is Parameter || it is Union }.map(::Nullable)
            is Intersection -> type.components + type.components.indices.flatMap { index ->
                val rest = type.components.filterIndexed { i, _ -> i != index }
                listOfNotNull(Intersection(rest).takeIf { rest.size > 1 }) +
                    simplifications(type.components[index]).filter { it !is Intersection && it !is Union }.map { simpler ->
                        Intersection(type.components.toMutableList().also { it[index] = simpler })
                    }
            }
            is Union -> type.components + type.components.indices.flatMap { index ->
                val rest = type.components.filterIndexed { i, _ -> i != index }
                listOfNotNull(Union(rest).takeIf { rest.size > 1 }) +
                    simplifications(type.components[index]).filter { it == withoutQuestionMark(it) }.map { simpler ->
                        unionOf(type.components.toMutableList().also { it[index] = simpler })
                    }
            }
        }

        /** @return the kind of [type], for the coverage report of `TypeSpaceTests` */
        fun shapeOf(type: SpaceType): String = when (type) {
            is Named -> when {
                type.name == "Nothing" || type.name == "Any" -> type.name
                type.arguments.isNotEmpty() -> "generic"
                Declarations.bases.getValue(type.name).token == Declarations.Token.IS -> "token"
                Declarations.bases.getValue(type.name).isClass -> "class"
                else -> "interface"
            }
            is Parameter -> "parameter"
            is Nullable -> shapeOf(type.nested) + "?"
            is Intersection -> if (type.components.all { it is Nullable }) "intersection?" else "intersection"
            is Union -> "union"
        }
    }
}

/** Parses [SpaceType]s with the frontend, caching the results. */
internal class ParsedTypes {
    private val bySource = HashMap<String, BoundTypeReference?>()

    /** @return the frontend's representation of [type], or `null` if parsing or binding it fails */
    fun of(type: SpaceType): BoundTypeReference? = bySource.getOrPut(type.source) {
        runCatching { TypeGrid.swCtx.parseTypeIn("Ctx", type.source) }.getOrNull()
    }
}

/**
 * Shrinks a failing pair of types to a minimal one, so the test failures show small examples: tries
 * [TypeSpace.simplifications] on either type for as long as [fails] stays true.
 * @param fails must be true for [a] and [b]
 */
internal fun reducePair(a: SpaceType, b: SpaceType, fails: (SpaceType, SpaceType) -> Boolean): Pair<SpaceType, SpaceType> {
    var current = a to b
    while (true) {
        val candidates = TypeSpace.simplifications(current.first).map { it to current.second } +
            TypeSpace.simplifications(current.second).map { current.first to it }
        current = candidates.firstOrNull { (x, y) -> fails(x, y) } ?: return current
    }
}
