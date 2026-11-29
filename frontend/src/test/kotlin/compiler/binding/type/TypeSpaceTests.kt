package compiler.compiler.binding.type

import compiler.binding.basetype.BoundBaseType
import compiler.binding.type.BoundTypeReference
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.doubles.shouldBeGreaterThan
import io.kotest.matchers.ints.shouldBeGreaterThan
import java.io.File

/**
 * The subtype relation of the frontend over [TypeSpace]: that it is the relation [ExpectedSubtyping] expects where
 * that decides, that a type is below what it was widened to, and the laws `UnificationPropertiesTests` checks over
 * [TypeGrid]. What the space covers is written to `target/type-space-report.txt`.
 *
 * `-Demerge.typespace.seed` and `-Demerge.typespace.size` draw another sample, or a larger one.
 */
class TypeSpaceTests : FreeSpec({
    val seed = System.getProperty("emerge.typespace.seed")?.toLong() ?: DEFAULT_SEED
    val sampleSize = System.getProperty("emerge.typespace.size")?.toInt() ?: DEFAULT_SAMPLE_SIZE
    val space = TypeSpace(seed, sampleSize)
    val parsed = ParsedTypes()

    val types: List<Pair<Ty, BoundTypeReference>> = space.types.mapNotNull { ty -> parsed.of(ty)?.let { ty to it } }

    fun frontendBelow(a: BoundTypeReference, b: BoundTypeReference): Boolean? = try {
        a.isSubtypeOf(b)
    } catch (_: Exception) {
        null
    } catch (_: StackOverflowError) {
        null
    }

    val below: Array<ByteArray> = Array(types.size) { i ->
        ByteArray(types.size) { j ->
            when (frontendBelow(types[i].second, types[j].second)) {
                true -> TRUE
                false -> FALSE
                null -> THREW
            }
        }
    }

    "the declarations are the ones of the module" {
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

    "the frontend reads every type of the space" {
        space.types.filter { parsed.of(it) == null }.map { it.source }.shouldBeNone()
    }

    "deciding doesn't throw" {
        types.indices.flatMap { i ->
            types.indices.filter { j -> below[i][j] == THREW }.map { j -> "${types[i].first.source} to ${types[j].first.source}" }
        }.shouldBeNone()
    }

    "a type is below what it is widened to" {
        space.widened.mapNotNull { (narrow, wide) ->
            val a = parsed.of(narrow) ?: return@mapNotNull "${narrow.source} is not read"
            val b = parsed.of(wide) ?: return@mapNotNull "${wide.source} is not read"
            "${narrow.source} is not below ${wide.source}".takeUnless { frontendBelow(a, b) == true }
        }.distinct().shouldBeNone()
    }

    "what a type is widened to is not expected to be above it" {
        space.widened
            .filter { (narrow, wide) -> ExpectedSubtyping.below(narrow, wide) == false }
            .map { (narrow, wide) -> "${narrow.source} to ${wide.source}" }
            .distinct()
            .shouldBeNone()
    }

    "the relation is the expected one" {
        fun disagrees(a: Ty, b: Ty): Boolean {
            val expected = ExpectedSubtyping.below(a, b) ?: return false
            val frontendA = parsed.of(a) ?: return false
            val frontendB = parsed.of(b) ?: return false
            return frontendBelow(frontendA, frontendB) != expected
        }

        val reduced = LinkedHashMap<Pair<Ty, Ty>, Int>()
        for (i in types.indices) {
            for (j in types.indices) {
                val expected = ExpectedSubtyping.below(types[i].first, types[j].first) ?: continue
                if ((below[i][j] == TRUE) == expected && below[i][j] != THREW) {
                    continue
                }
                reduced.merge(reducePair(types[i].first, types[j].first, ::disagrees), 1, Int::plus)
            }
        }

        reduced.entries
            .sortedByDescending { it.value }
            .map { (pair, count) ->
                val (a, b) = pair
                val verdict = if (ExpectedSubtyping.below(a, b) == true) "is expected to be" else "is not expected to be"
                "${a.source} $verdict below ${b.source} ($count pairs come down to this one)"
            }
            .shouldBeNone()
    }

    "a union is below exactly what each of its components is below" {
        types.flatMap { (ty, union) ->
            val components = when {
                ty is Union -> ty.components
                ty is Nullable && ty.of is Union -> ty.of.components.map(TypeSpace::nullable)
                else -> return@flatMap emptyList()
            }.map { parsed.of(it) ?: return@flatMap listOf("${it.source} is not read") }
            types.mapNotNull { (otherTy, other) ->
                val unionBelow = frontendBelow(union, other)
                val componentsBelow = components.map { frontendBelow(it, other) }
                "${ty.source} to ${otherTy.source}: $unionBelow, the components $componentsBelow"
                    .takeUnless { unionBelow == componentsBelow.all { it == true } }
            }
        }.shouldBeNone()
    }

    "every type is below itself" {
        types.indices.filter { below[it][it] != TRUE }.map { types[it].first.source }.shouldBeNone()
    }

    "the relation is transitive" {
        val violations = mutableListOf<String>()
        for (i in types.indices) {
            for (j in types.indices) {
                if (below[i][j] != TRUE || i == j) continue
                for (k in types.indices) {
                    if (below[j][k] == TRUE && below[i][k] == FALSE) {
                        violations.add("${types[i].first.source} below ${types[j].first.source} below ${types[k].first.source}")
                    }
                }
            }
        }
        violations.shouldBeNone()
    }

    "instantiating type parameters within their bounds keeps the relation" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            val instances = types.map { (_, t) -> runCatching { t.instantiateAllParameters(bindings) }.getOrNull() }
            types.indices.flatMap { i ->
                types.indices.filter { below[i][it] == TRUE }.mapNotNull { j ->
                    val a = instances[i]
                    val b = instances[j]
                    val result = if (a == null || b == null) null else frontendBelow(a, b)
                    if (result == true) null else
                        "in $ctxStr: ${types[i].first.source} below ${types[j].first.source}, but not $a below $b" +
                            if (result == null) " (threw)" else ""
                }
            }
        }.shouldBeNone()
    }

    "the space covers every kind of type against every kind" {
        val shapes = types.map { TypeSpace.shapeOf(it.first) }
        val shapeNames = shapes.distinct().sorted()
        class Cell(var pairs: Int = 0, var below: Int = 0, var decided: Int = 0)
        val cells = shapeNames.associateWith { shapeNames.associateWith { Cell() } }
        var decided = 0
        for (i in types.indices) {
            for (j in types.indices) {
                val cell = cells.getValue(shapes[i]).getValue(shapes[j])
                cell.pairs++
                if (below[i][j] == TRUE) cell.below++
                if (ExpectedSubtyping.below(types[i].first, types[j].first) != null) {
                    cell.decided++
                    decided++
                }
            }
        }

        val nPairs = types.size.toLong() * types.size
        val report = buildString {
            appendLine("type space: seed $seed, ${types.size} types, $nPairs pairs, ${"%.1f".format(100.0 * decided / nPairs)}% with an expected answer")
            appendLine()
            appendLine("types by kind:")
            for (shape in shapeNames) {
                appendLine("  ${shape.padEnd(14)} ${shapes.count { it == shape }}")
            }
            appendLine()
            appendLine("per kind of the subtype (rows) and of the supertype (columns): pairs / of them below / with an expected answer")
            appendLine(" ".repeat(14) + shapeNames.joinToString("") { it.padStart(22) })
            for (row in shapeNames) {
                appendLine(row.padEnd(14) + shapeNames.joinToString("") { column ->
                    val cell = cells.getValue(row).getValue(column)
                    "${cell.pairs}/${cell.below}/${cell.decided}".padStart(22)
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
