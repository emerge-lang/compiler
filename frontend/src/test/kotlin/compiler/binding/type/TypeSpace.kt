package compiler.compiler.binding.type

import compiler.binding.type.BoundTypeReference
import kotlin.random.Random

internal enum class Mut(val keyword: String) {
    READ("read"), MUT("mut"), CONST("const"), OWN("own");

    infix fun fits(target: Mut): Boolean = this == target || this == OWN || target == READ

    infix fun meet(other: Mut): Mut = when {
        this == other -> this
        this == READ -> other
        other == READ -> this
        else -> OWN
    }
}

internal enum class Variance(val prefix: String) { EXACT(""), IN("in "), OUT("out ") }

internal sealed interface Arg {
    val source: String

    data class Of(val variance: Variance, val type: Ty) : Arg {
        override val source get() = variance.prefix + type.source
    }

    data object Star : Arg {
        override val source get() = "*"
    }
}

/**
 * A type as source code writes it within `Ctx` of [TypeGrid], apart from the frontend's representation: what
 * [TypeSpace] generates and [ExpectedSubtyping] decides over.
 */
internal sealed interface Ty {
    val source: String
}

/** a class or an interface, `Any` and `Nothing` among them */
internal data class Named(val mut: Mut, val name: String, val args: List<Arg> = emptyList()) : Ty {
    override val source: String
        get() = (if (mut == Mut.READ) "" else mut.keyword + " ") + name +
            if (args.isEmpty()) "" else args.joinToString(prefix = "<", postfix = ">") { it.source }
}

/** a type parameter of `Ctx`; [narrowed] is the `!` */
internal data class Param(val mut: Mut?, val name: String, val narrowed: Boolean = false) : Ty {
    override val source: String
        get() = (mut?.let { it.keyword + " " } ?: "") + name + if (narrowed) "!" else ""
}

/**
 * [of] is a [Named], a [Param] or a [Union]. A union takes null where a component is written to: `A | B?`, and
 * `A | B? & C?`, but not `A | B & C?`, whose last component is an intersection that doesn't. So [of] is a union
 * with a component that [TypeSpace.canBeWrittenNullable], the last of which gets the `?`.
 */
internal data class Nullable(val of: Ty) : Ty {
    override val source: String
        get() {
            if (of !is Union) {
                return of.source + "?"
            }
            val nullableComponent = of.components.indexOfLast(TypeSpace::canBeWrittenNullable)
            check(nullableComponent >= 0) { "no component of ${of.source} can be written with a ?" }
            return of.components
                .mapIndexed { index, component -> if (index == nullableComponent) TypeSpace.nullable(component) else component }
                .joinToString(" | ") { it.source }
        }
}

/** [components] are no intersections themselves */
internal data class Inter(val components: List<Ty>) : Ty {
    override val source get() = components.joinToString(" & ") { it.source }
}

/**
 * `A | B`. The [components] are no unions themselves, and none is written with a `?`: the union as a whole is
 * [Nullable] where it takes null. An intersection binds tighter, so a component may be an [Inter], and an [Inter]
 * never holds a union.
 */
internal data class Union(val components: List<Ty>) : Ty {
    override val source get() = components.joinToString(" | ") { it.source }
}

/**
 * What [TypeGrid.moduleSource] declares, as [ExpectedSubtyping] and [TypeSpace] need it. `TypeSpaceTests` holds the
 * inheritance against the frontend's reading of the module.
 */
internal object Declarations {
    enum class Token { IS, NOT, EITHER }

    class Base(
        val name: String,
        val isClass: Boolean,
        val token: Token,
        val parameters: List<String> = emptyList(),
        /** written with the [parameters] as [Param]s */
        val supertypes: List<Named> = emptyList(),
    )

    private fun ref(name: String, vararg args: Ty) = Named(Mut.READ, name, args.map { Arg.Of(Variance.EXACT, it) })
    private fun param(name: String) = Param(null, name)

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
    val bounds: Map<String, Ty> = mapOf(
        "P" to Nullable(ref("Any")),
        "Q" to ref("A"),
        "R" to Nullable(ref("A")),
        "F" to Named(Mut.READ, "Ord", listOf(Arg.Of(Variance.IN, param("F")))),
        "S" to Named(Mut.READ, "Seq", listOf(Arg.Of(Variance.OUT, param("P")))),
        "T" to Inter(listOf(ref("A"), ref("B"))),
        "U" to param("R"),
    )

    val top: Ty = Nullable(ref("Any"))
    val bottom: Ty = Named(Mut.OWN, "Nothing")

    /** the base types [name] inherits from directly, with the ones no declaration writes */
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

    fun inherits(sub: String, sup: String): Boolean =
        sub == sup || sub == "Nothing" || directSupertypes(sub).any { inherits(it.name, sup) }
}

/**
 * Types built from the dimensions a type has, over the declarations of [TypeGrid]: every type without type arguments
 * and intersections, [families] of parameterized types, and a sample of the ones with and of unions, drawn with a fixed seed.
 * For a type of the sample, the space also holds what it [widenings] to, so that types which are related are not left
 *
 * Not generated: `Dep`, `Slf` and `H` (type arguments would have to fit bounds), `own` type arguments but
 * `own Nothing`, and `const` references to tokens, which source code cannot write. [TypeGrid] has some of those.
 * No type parameter of `Ctx` is bounded by a union; [TypeGrid.instantiations] bind some to unions.
 */
internal class TypeSpace(seed: Long, sampleSize: Int) {
    private val random = Random(seed)

    private val leafNames = Declarations.bases.values.filter { it.parameters.isEmpty() }.map { it.name }
    private val genericNames = Declarations.bases.values.filter { it.parameters.isNotEmpty() }.map { it.name }
    private val parameterNames = Declarations.bounds.keys.toList()

    private fun mutabilitiesOf(name: String) =
        if (Declarations.bases.getValue(name).token == Declarations.Token.IS) Mut.entries - Mut.CONST else Mut.entries

    val leaves: List<Ty> = buildList {
        for (name in leafNames) {
            for (mut in mutabilitiesOf(name)) {
                add(Named(mut, name))
                add(Nullable(Named(mut, name)))
            }
        }
        for (name in parameterNames) {
            for (mut in listOf(null) + Mut.entries) {
                add(Param(mut, name))
                add(Param(mut, name, narrowed = true))
                add(Nullable(Param(mut, name)))
            }
        }
    }

    private fun <T> List<T>.pick(): T = this[random.nextInt(size)]

    private fun leaf(): Ty = leaves.pick()

    private fun generic(depth: Int): Ty {
        val base = Declarations.bases.getValue(genericNames.pick())
        val args = base.parameters.map {
            if (random.nextInt(10) == 0) Arg.Star else Arg.Of(Variance.entries.pick(), asArgument(type(depth - 1)))
        }
        val named = Named(Mut.entries.pick(), base.name, args)
        return if (random.nextInt(5) == 0) Nullable(named) else named
    }

    private fun intersection(depth: Int): Ty {
        val ofAnything = random.nextInt(4) == 0
        val mutability = Mut.entries.pick()
        val components = List(2 + random.nextInt(2)) {
            val component = if (random.nextInt(4) == 0 && depth > 0) generic(depth) else leaf()
            val isToken = generateSequence(component) { (it as? Nullable)?.of }.last()
                .let { it is Named && Declarations.bases.getValue(it.name).token == Declarations.Token.IS }
            when {
                ofAnything -> component
                random.nextBoolean() || (isToken && mutability == Mut.CONST) -> withMutability(component, Mut.READ)
                else -> withMutability(component, mutability)
            }
        }
            .filter { ofAnything || !isClass(it) }
            .distinctBy { it.source }
        return when (components.size) {
            0 -> leaf()
            1 -> components.single()
            else -> Inter(components)
        }
    }

    private fun isClass(type: Ty): Boolean = when (type) {
        is Named -> Declarations.bases.getValue(type.name).isClass
        is Nullable -> isClass(type.of)
        else -> false
    }

    private fun union(depth: Int): Ty {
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

    private fun type(depth: Int): Ty = when {
        depth == 0 -> leaf()
        else -> when (random.nextInt(20)) {
            in 0..5 -> leaf()
            in 6..13 -> generic(depth)
            in 14..16 -> intersection(depth)
            else -> union(depth - 1)
        }
    }

    /**
     * Each parameterized type over a few types that are related, with each variance: families of types of which
     * many are below another, which a sample seldom draws.
     */
    val families: List<Ty> = buildList {
        val arguments = listOf(
            Named(Mut.READ, "A"), Named(Mut.READ, "C"), Named(Mut.MUT, "A"), Nullable(Named(Mut.READ, "A")), Named(Mut.OWN, "Nothing"),
            Union(listOf(Named(Mut.READ, "A"), Named(Mut.READ, "B"))), Union(listOf(Named(Mut.READ, "C"), Named(Mut.READ, "B"))),
            Union(listOf(Named(Mut.READ, "A"), Named(Mut.READ, "C"))),
        )
        for (base in Declarations.bases.values.filter { it.parameters.size == 1 }) {
            for (argument in arguments) {
                for (variance in Variance.entries) {
                    add(Named(Mut.READ, base.name, listOf(Arg.Of(variance, argument))))
                }
            }
        }
        for (base in Declarations.bases.values.filter { it.parameters.size == 2 }) {
            val a = Named(Mut.READ, "A")
            val c = Named(Mut.READ, "C")
            for ((first, second) in listOf(a to c, c to a)) {
                add(Named(Mut.READ, base.name, listOf(Arg.Of(Variance.EXACT, first), Arg.Of(Variance.EXACT, second))))
                add(Named(Mut.READ, base.name, listOf(Arg.Of(Variance.OUT, first), Arg.Of(Variance.IN, second))))
            }
        }
    }

    /** the types the space consists of, by their source, in the order they were generated */
    val types: List<Ty>

    /** for some of [types], types of the space that each is below by how it was built */
    val widened: List<Pair<Ty, Ty>>

    init {
        val all = LinkedHashMap<String, Ty>()
        val edges = mutableListOf<Pair<Ty, Ty>>()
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
            val unionOfSampled = if (sampled is Nullable) sampled.of else sampled
            if (unionOfSampled is Union) {
                for (component in unionOfSampled.components) {
                    all.putIfAbsent(component.source, component)
                    edges.add(component to sampled)
                }
            }
            if (random.nextInt(3) == 0) {
                val wider = widenings(sampled)
                for (w in wider.shuffled(random).take(2)) {
                    all.putIfAbsent(w.source, w)
                    edges.add(sampled to w)
                }
            }
        }
        for (leaf in leaves) {
            for (w in widenings(leaf)) {
                all.putIfAbsent(w.source, w)
                edges.add(leaf to w)
            }
        }
        types = all.values.toList()
        widened = edges
    }

    companion object {
        /** as a type argument: `own` is none, but of `Nothing` */
        fun asArgument(type: Ty): Ty = when (type) {
            is Named -> if (type.mut == Mut.OWN && type.name != "Nothing") type.copy(mut = Mut.MUT) else type
            is Param -> if (type.mut == Mut.OWN) type.copy(mut = Mut.MUT) else type
            is Nullable -> Nullable(asArgument(type.of))
            is Inter -> Inter(type.components.map(::asArgument))
            is Union -> Union(type.components.map(::asArgument))
        }

        fun withMutability(type: Ty, mut: Mut): Ty = when (type) {
            is Named -> type.copy(mut = mut)
            is Param -> type.copy(mut = mut)
            is Nullable -> Nullable(withMutability(type.of, mut))
            is Inter -> Inter(type.components.map { withMutability(it, mut) })
            is Union -> Union(type.components.map { withMutability(it, mut) })
        }

        fun nonNull(type: Ty): Ty = when (type) {
            is Named -> type
            is Param -> type.copy(narrowed = true)
            is Nullable -> nonNull(type.of)
            is Inter -> Inter(type.components.map(::nonNull))
            is Union -> Union(type.components.map(::nonNull))
        }

        /** the type as it is written without any `?`; a type parameter may still be null by its bound */
        fun withoutQuestionMark(type: Ty): Ty = when (type) {
            is Named, is Param -> type
            is Nullable -> withoutQuestionMark(type.of)
            is Inter -> Inter(type.components.map(::withoutQuestionMark))
            is Union -> Union(type.components.map(::withoutQuestionMark))
        }

        /** whether source code can write the `?` of the type: not behind the `!` of a type parameter */
        fun canBeWrittenNullable(type: Ty): Boolean = when (type) {
            is Named, is Nullable -> true
            is Param -> !type.narrowed
            is Inter -> type.components.all(::canBeWrittenNullable)
            is Union -> type.components.any(::canBeWrittenNullable)
        }

        /** the union of [components] that are written without a `?`: flat, each component once; the component where it is one */
        fun unionOf(components: List<Ty>): Ty {
            val flat = components.flatMap { if (it is Union) it.components else listOf(it) }.distinctBy { it.source }
            return flat.singleOrNull() ?: Union(flat)
        }

        /** the bound of the parameter, as the mutability and the `!` written on the reference make it */
        fun effectiveBound(param: Param): Ty {
            var bound = Declarations.bounds.getValue(param.name)
            if (param.mut != null) {
                bound = withMutability(bound, param.mut)
            }
            if (param.narrowed) {
                bound = nonNull(bound)
            }
            return bound
        }

        /**
         * Types [type] is below, each one step away: a mutability that promises less, `?`, a declared supertype, the
         * bound of a type parameter, a type argument that says less, an intersection with a component dropped, a
         * union with a component widened.
         * That each step widens is what the type system is to do; nothing here is taken from the frontend.
         */
        fun widenings(type: Ty): List<Ty> = when (type) {
            is Named -> buildList {
                if (type.mut != Mut.READ) add(type.copy(mut = Mut.READ))
                if (type.mut == Mut.OWN) {
                    add(type.copy(mut = Mut.MUT))
                    if (!ExpectedSubtyping.mayBeToken(type) && Declarations.bases.getValue(type.name).token != Declarations.Token.IS) {
                        add(type.copy(mut = Mut.CONST))
                    }
                }
                add(Nullable(type))
                if (type.name != "Nothing") {
                    for (supertype in Declarations.directSupertypes(type.name)) {
                        if (supertype.name == "NonToken" && ExpectedSubtyping.mayBeToken(type)) continue
                        ExpectedSubtyping.supertypeAt(type, supertype.name)?.let(::add)
                    }
                }
                type.args.forEachIndexed { index, arg ->
                    fun with(replacement: Arg) = type.copy(args = type.args.toMutableList().also { it[index] = replacement })
                    if (arg is Arg.Of) {
                        add(with(Arg.Star))
                        when (arg.variance) {
                            Variance.EXACT -> {
                                add(with(Arg.Of(Variance.OUT, arg.type)))
                                add(with(Arg.Of(Variance.IN, arg.type)))
                            }
                            Variance.OUT -> widenings(arg.type).forEach { add(with(Arg.Of(Variance.OUT, asArgument(it)))) }
                            Variance.IN -> {}
                        }
                    }
                }
            }
            is Param -> buildList {
                if (type.mut != null) add(type.copy(mut = null))
                if (type.mut == Mut.OWN) add(type.copy(mut = Mut.MUT))
                if (type.narrowed) add(type.copy(narrowed = false))
                add(Nullable(type.copy(narrowed = false)))
                add(effectiveBound(type))
            }
            is Nullable -> widenings(type.of).map { if (it is Nullable) it else nullable(it) }
            is Inter -> type.components.indices.map { dropped ->
                val rest = type.components.filterIndexed { index, _ -> index != dropped }
                rest.singleOrNull() ?: Inter(rest)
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

        /** [type], taking null */
        fun nullable(type: Ty): Ty = when (type) {
            is Named -> Nullable(type)
            is Param -> Nullable(type.copy(narrowed = false))
            is Nullable -> type
            is Inter -> Inter(type.components.map(::nullable))
            is Union -> Nullable(type)
        }

        /** smaller types that keep part of what [type] is made of, to reduce a pair that fails a check to a small one */
        fun simplifications(type: Ty): List<Ty> = when (type) {
            is Named -> buildList {
                if (type.mut != Mut.READ) add(type.copy(mut = Mut.READ))
                type.args.forEachIndexed { index, arg ->
                    fun with(replacement: Arg) = type.copy(args = type.args.toMutableList().also { it[index] = replacement })
                    if (arg is Arg.Of) {
                        add(arg.type)
                        if (arg.variance != Variance.EXACT) add(with(Arg.Of(Variance.EXACT, arg.type)))
                        simplifications(arg.type).forEach { add(with(Arg.Of(arg.variance, it))) }
                    } else {
                        add(with(Arg.Of(Variance.OUT, Declarations.top)))
                    }
                }
            }
            is Param -> buildList {
                if (type.mut != null) add(type.copy(mut = null))
                if (type.narrowed) add(type.copy(narrowed = false))
            }
            is Nullable -> listOf(type.of) + simplifications(type.of).filter { it is Named || it is Param || it is Union }.map(::Nullable)
            is Inter -> type.components + type.components.indices.flatMap { index ->
                val rest = type.components.filterIndexed { i, _ -> i != index }
                listOfNotNull(Inter(rest).takeIf { rest.size > 1 }) +
                    simplifications(type.components[index]).filter { it !is Inter && it !is Union }.map { simpler ->
                        Inter(type.components.toMutableList().also { it[index] = simpler })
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

        /** what kind of type it is, to count what the space covers */
        fun shapeOf(type: Ty): String = when (type) {
            is Named -> when {
                type.name == "Nothing" || type.name == "Any" -> type.name
                type.args.isNotEmpty() -> "generic"
                Declarations.bases.getValue(type.name).token == Declarations.Token.IS -> "token"
                Declarations.bases.getValue(type.name).isClass -> "class"
                else -> "interface"
            }
            is Param -> "parameter"
            is Nullable -> shapeOf(type.of) + "?"
            is Inter -> if (type.components.all { it is Nullable }) "intersection?" else "intersection"
            is Union -> "union"
        }
    }
}

/** the frontend's types of [Ty]s, by their source */
internal class ParsedTypes {
    private val bySource = HashMap<String, BoundTypeReference?>()

    /** null where the frontend cannot read the type */
    fun of(type: Ty): BoundTypeReference? = bySource.getOrPut(type.source) {
        runCatching { TypeGrid.swCtx.parseTypeIn("Ctx", type.source) }.getOrNull()
    }
}

/** a pair that [fails] as the given one does, of types that no [TypeSpace.simplifications] makes smaller while it still fails */
internal fun reducePair(a: Ty, b: Ty, fails: (Ty, Ty) -> Boolean): Pair<Ty, Ty> {
    var current = a to b
    while (true) {
        val candidates = TypeSpace.simplifications(current.first).map { it to current.second } +
            TypeSpace.simplifications(current.second).map { current.first to it }
        current = candidates.firstOrNull { (x, y) -> fails(x, y) } ?: return current
    }
}
