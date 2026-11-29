package compiler.compiler.binding.type

import compiler.binding.basetype.BoundBaseType
import compiler.binding.type.BoundTypeReference
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.doubles.shouldBeGreaterThan
import io.kotest.matchers.ints.shouldBeGreaterThan
import java.io.File

/**
 * Tests the subtyping of the frontend on all pairs of types in a [TypeSpace]:
 * * the results must match [ExpectedSubtyping], where that has an answer
 * * every type must be a subtype of its [TypeSpace.widenings]
 * * subtyping must be reflexive, transitive and survive instantiating type parameters, as `UnificationPropertiesTests`
 *   checks for [TypeGrid]
 *
 * A report of which kinds of types got covered is written to `target/type-space-report.txt`.
 *
 * Use `-Demerge.typespace.seed=N` to test a different sample and `-Demerge.typespace.size=N` for a larger one.
 */
class TypeSpaceTests : FreeSpec({
    val seed = System.getProperty("emerge.typespace.seed")?.toLong() ?: DEFAULT_SEED
    val sampleSize = System.getProperty("emerge.typespace.size")?.toInt() ?: DEFAULT_SAMPLE_SIZE
    val space = TypeSpace(seed, sampleSize)
    val parsed = ParsedTypes()

    val types: List<Pair<SpaceType, BoundTypeReference>> = space.types.mapNotNull { type -> parsed.of(type)?.let { type to it } }

    /** @return `null` if the frontend throws */
    fun frontendIsSubtypeOf(a: BoundTypeReference, b: BoundTypeReference): Boolean? = try {
        a.isSubtypeOf(b)
    } catch (_: Exception) {
        null
    } catch (_: StackOverflowError) {
        null
    }

    // computing this is the expensive part, so all the tests share it. ByteArrays because there are millions of pairs
    val isSubtype: Array<ByteArray> = Array(types.size) { i ->
        ByteArray(types.size) { j ->
            when (frontendIsSubtypeOf(types[i].second, types[j].second)) {
                true -> TRUE
                false -> FALSE
                null -> THREW
            }
        }
    }

    "Declarations matches the module" {
        val context = TypeGrid.swCtx.getRegisteredModule(CanonicalElementName.Package(listOf("testmodule"))).sourceFiles.first().context
        fun baseType(name: String): BoundBaseType = context.resolveBaseType(name).first()
        val names = Declarations.bases.keys
        names.flatMap { sub ->
            val base = Declarations.bases.getValue(sub)
            val frontendBase = baseType(sub)
            val frontendToken = when {
                frontendBase.isToken -> Declarations.Token.IS
                frontendBase.isNonToken -> Declarations.Token.NOT
                else -> Declarations.Token.EITHER
            }
            listOfNotNull(
                "$sub: token ${base.token}, in the module $frontendToken".takeIf { base.token != frontendToken },
                "$sub: class ${base.isClass}".takeIf { sub != "Nothing" && base.isClass == frontendBase.kind.allowsSubtypes },
                "$sub: parameters ${base.parameters}".takeIf { base.parameters != frontendBase.typeParameters.orEmpty().map { it.name } },
            ) + names.mapNotNull { sup ->
                "$sub inherits from $sup: ${Declarations.inherits(sub, sup)}"
                    .takeIf { Declarations.inherits(sub, sup) != (frontendBase isSubtypeOf baseType(sup)) }
            }
        }.shouldBeNone()
    }

    "the frontend can parse all types of the space" {
        space.types.filter { parsed.of(it) == null }.map { it.source }.shouldBeNone()
    }

    "subtyping doesn't throw" {
        types.indices.flatMap { i ->
            types.indices.filter { j -> isSubtype[i][j] == THREW }.map { j -> "${types[i].first.source} to ${types[j].first.source}" }
        }.shouldBeNone()
    }

    "a type is a subtype of its widenings" {
        space.widened.mapNotNull { (narrow, wide) ->
            val a = parsed.of(narrow) ?: return@mapNotNull "${narrow.source} cannot be parsed"
            val b = parsed.of(wide) ?: return@mapNotNull "${wide.source} cannot be parsed"
            "${narrow.source} is not a subtype of ${wide.source}".takeUnless { frontendIsSubtypeOf(a, b) == true }
        }.distinct().shouldBeNone()
    }

    "ExpectedSubtyping agrees with the widenings" {
        space.widened
            .filter { (narrow, wide) -> ExpectedSubtyping.isSubtypeOf(narrow, wide) == false }
            .map { (narrow, wide) -> "${narrow.source} to ${wide.source}" }
            .distinct()
            .shouldBeNone()
    }

    "subtyping is as expected" {
        fun disagrees(a: SpaceType, b: SpaceType): Boolean {
            val expected = ExpectedSubtyping.isSubtypeOf(a, b) ?: return false
            val frontendA = parsed.of(a) ?: return false
            val frontendB = parsed.of(b) ?: return false
            return frontendIsSubtypeOf(frontendA, frontendB) != expected
        }

        val reduced = LinkedHashMap<Pair<SpaceType, SpaceType>, Int>()
        for (i in types.indices) {
            for (j in types.indices) {
                val expected = ExpectedSubtyping.isSubtypeOf(types[i].first, types[j].first) ?: continue
                if ((isSubtype[i][j] == TRUE) == expected && isSubtype[i][j] != THREW) {
                    continue
                }
                reduced.merge(reducePair(types[i].first, types[j].first, ::disagrees), 1, Int::plus)
            }
        }

        reduced.entries
            .sortedByDescending { it.value }
            .map { (pair, count) ->
                val (a, b) = pair
                val verdict = if (ExpectedSubtyping.isSubtypeOf(a, b) == true) "should be" else "should not be"
                "${a.source} $verdict a subtype of ${b.source} (reduced from $count failing pairs)"
            }
            .shouldBeNone()
    }

    "a union is a subtype of exactly the types that all of its components are subtypes of" {
        types.flatMap { (unionType, union) ->
            val components = when {
                unionType is Union -> unionType.components
                unionType is Nullable && unionType.nested is Union -> unionType.nested.components.map(TypeSpace::nullable)
                else -> return@flatMap emptyList()
            }.map { parsed.of(it) ?: return@flatMap listOf("${it.source} cannot be parsed") }
            types.mapNotNull { (otherType, other) ->
                val unionIsSubtype = frontendIsSubtypeOf(union, other)
                val componentsAreSubtypes = components.map { frontendIsSubtypeOf(it, other) }
                "${unionType.source} to ${otherType.source}: $unionIsSubtype, the components $componentsAreSubtypes"
                    .takeUnless { unionIsSubtype == componentsAreSubtypes.all { it == true } }
            }
        }.shouldBeNone()
    }

    "subtyping is reflexive" {
        types.indices.filter { isSubtype[it][it] != TRUE }.map { types[it].first.source }.shouldBeNone()
    }

    "subtyping is transitive" {
        val violations = mutableListOf<String>()
        for (i in types.indices) {
            for (j in types.indices) {
                if (isSubtype[i][j] != TRUE || i == j) continue
                for (k in types.indices) {
                    if (isSubtype[j][k] == TRUE && isSubtype[i][k] == FALSE) {
                        violations.add("${types[i].first.source} is a subtype of ${types[j].first.source}, that of ${types[k].first.source}, but not ${types[i].first.source} of ${types[k].first.source}")
                    }
                }
            }
        }
        violations.shouldBeNone()
    }

    "subtyping holds for all instantiations of the type parameters" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            val instances = types.map { (_, t) -> runCatching { t.instantiateAllParameters(bindings) }.getOrNull() }
            types.indices.flatMap { i ->
                types.indices.filter { isSubtype[i][it] == TRUE }.mapNotNull { j ->
                    val a = instances[i]
                    val b = instances[j]
                    val result = if (a == null || b == null) null else frontendIsSubtypeOf(a, b)
                    if (result == true) null else
                        "in $ctxStr: ${types[i].first.source} is a subtype of ${types[j].first.source}, but $a is not a subtype of $b" +
                            if (result == null) " (threw)" else ""
                }
            }
        }.shouldBeNone()
    }

    "the space covers all kinds of types" {
        val shapes = types.map { TypeSpace.shapeOf(it.first) }
        val shapeNames = shapes.distinct().sorted()
        class Cell(var pairs: Int = 0, var subtypes: Int = 0, var decided: Int = 0)
        val cells = shapeNames.associateWith { shapeNames.associateWith { Cell() } }
        var decided = 0
        for (i in types.indices) {
            for (j in types.indices) {
                val cell = cells.getValue(shapes[i]).getValue(shapes[j])
                cell.pairs++
                if (isSubtype[i][j] == TRUE) cell.subtypes++
                if (ExpectedSubtyping.isSubtypeOf(types[i].first, types[j].first) != null) {
                    cell.decided++
                    decided++
                }
            }
        }

        val nPairs = types.size.toLong() * types.size
        val report = buildString {
            appendLine("type space: seed $seed, ${types.size} types, $nPairs pairs, ${"%.1f".format(100.0 * decided / nPairs)}% with an expected result")
            appendLine()
            appendLine("types by kind:")
            for (shape in shapeNames) {
                appendLine("  ${shape.padEnd(14)} ${shapes.count { it == shape }}")
            }
            appendLine()
            appendLine("per kind of the subtype (rows) and of the supertype (columns): pairs / subtypes / with an expected result")
            appendLine(" ".repeat(14) + shapeNames.joinToString("") { it.padStart(22) })
            for (row in shapeNames) {
                appendLine(row.padEnd(14) + shapeNames.joinToString("") { column ->
                    val cell = cells.getValue(row).getValue(column)
                    "${cell.pairs}/${cell.subtypes}/${cell.decided}".padStart(22)
                })
            }
        }
        File("target").mkdirs()
        File("target/type-space-report.txt").writeText(report)

        ALL_SHAPES.filter { shape -> shapes.count { it == shape } < 4 }.shouldBeNone()
        (decided.toDouble() / nPairs) shouldBeGreaterThan 0.5
        space.widened.size shouldBeGreaterThan 500
    }
})

private const val DEFAULT_SEED = 20261128L
private const val DEFAULT_SAMPLE_SIZE = 1000

private const val FALSE: Byte = 0
private const val TRUE: Byte = 1
private const val THREW: Byte = 2

private val ALL_SHAPES = listOf("Any", "Nothing", "class", "interface", "token", "generic", "parameter", "intersection", "union")
    .flatMap { listOf(it, "$it?") }
