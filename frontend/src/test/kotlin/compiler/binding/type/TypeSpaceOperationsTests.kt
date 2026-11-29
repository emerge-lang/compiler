package compiler.compiler.binding.type

import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import compiler.binding.type.BoundTypeReference
import io.kotest.core.spec.style.FreeSpec

/**
 * Tests [BoundTypeReference.closestCommonSupertypeWith] and [intersect] on pairs of types from a [TypeSpace].
 * `CommonTypesTests` additionally checks [intersect] with the type parameters instantiated, on [TypeGrid].
 */
class TypeSpaceOperationsTests : FreeSpec({
    val seed = System.getProperty("emerge.typespace.seed")?.toLong() ?: 20261128L
    val sampleSize = System.getProperty("emerge.typespace.operations.size")?.toInt() ?: 400
    val space = TypeSpace(seed, sampleSize)
    val parsed = ParsedTypes()

    fun isSubtype(a: BoundTypeReference, b: BoundTypeReference): Boolean = try {
        a.isSubtypeOf(b)
    } catch (_: Exception) {
        false
    }

    /**
     * @return a description for each pair of types in the space for which [fails] is true, reduced with [reducePair]
     */
    fun violations(describe: (SpaceType, SpaceType) -> String, fails: (BoundTypeReference, BoundTypeReference) -> Boolean): List<String> {
        fun failsOf(a: SpaceType, b: SpaceType): Boolean {
            val frontendA = parsed.of(a) ?: return false
            val frontendB = parsed.of(b) ?: return false
            return try {
                fails(frontendA, frontendB)
            } catch (_: Exception) {
                true
            }
        }

        val reduced = LinkedHashMap<Pair<SpaceType, SpaceType>, Int>()
        for (a in space.types) {
            for (b in space.types) {
                if (failsOf(a, b)) {
                    reduced.merge(reducePair(a, b, ::failsOf), 1, Int::plus)
                }
            }
        }
        return reduced.entries.sortedByDescending { it.value }.map { (pair, count) ->
            describe(pair.first, pair.second) + " (reduced from $count failing pairs)"
        }
    }

    "the closest common supertype is a supertype of both types" {
        violations({ a, b ->
            val common = runCatching { parsed.of(a)!!.closestCommonSupertypeWith(parsed.of(b)!!).toString() }.getOrElse { "(threw ${it::class.simpleName})" }
            "${a.source} and ${b.source}: $common"
        }) { a, b ->
            val common = a.closestCommonSupertypeWith(b)
            !isSubtype(a, common) || !isSubtype(b, common)
        }.shouldBeNone()
    }

    "the closest common supertype may be a token if either of the types may be" {
        violations({ a, b -> "${a.source} and ${b.source}: ${parsed.of(a)!!.closestCommonSupertypeWith(parsed.of(b)!!)}" }) { a, b ->
            !a.closestCommonSupertypeWith(b).mayBeToken && (a.mayBeToken || b.mayBeToken)
        }.shouldBeNone()
    }

    "the intersection is a subtype of both types" {
        violations({ a, b ->
            val intersection = runCatching { parsed.of(a)!!.intersect(parsed.of(b)!!).toString() }.getOrElse { "(threw ${it::class.simpleName})" }
            "${a.source} and ${b.source}: $intersection"
        }) { a, b ->
            val intersection = a.intersect(b)
            !isSubtype(intersection, a) || !isSubtype(intersection, b)
        }.shouldBeNone()
    }
})
