package compiler.compiler.binding.type

import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import compiler.binding.type.BoundTypeReference
import io.kotest.core.spec.style.FreeSpec

/**
 * What the frontend computes of two types, over [TypeSpace]: the closest common supertype is above both, the
 * intersection below both. `CommonTypesTests` checks the intersection with type parameters instantiated, over [TypeGrid].
 */
class TypeSpaceOperationsTests : FreeSpec({
    val seed = System.getProperty("emerge.typespace.seed")?.toLong() ?: 20261128L
    val sampleSize = System.getProperty("emerge.typespace.operations.size")?.toInt() ?: 400
    val space = TypeSpace(seed, sampleSize)
    val parsed = ParsedTypes()

    fun below(a: BoundTypeReference, b: BoundTypeReference): Boolean = try {
        a.isSubtypeOf(b)
    } catch (_: Exception) {
        false
    }

    /** the pairs of the space that [fails] holds of, each reduced to a small one that it still holds of */
    fun violations(describe: (Ty, Ty) -> String, fails: (BoundTypeReference, BoundTypeReference) -> Boolean): List<String> {
        fun failsOf(a: Ty, b: Ty): Boolean {
            val frontendA = parsed.of(a) ?: return false
            val frontendB = parsed.of(b) ?: return false
            return try {
                fails(frontendA, frontendB)
            } catch (_: Exception) {
                true
            }
        }

        val reduced = LinkedHashMap<Pair<Ty, Ty>, Int>()
        for (a in space.types) {
            for (b in space.types) {
                if (failsOf(a, b)) {
                    reduced.merge(reducePair(a, b, ::failsOf), 1, Int::plus)
                }
            }
        }
        return reduced.entries.sortedByDescending { it.value }.map { (pair, count) ->
            describe(pair.first, pair.second) + " ($count pairs come down to this one)"
        }
    }

    "the closest common supertype is above both types" {
        violations({ a, b ->
            val common = runCatching { parsed.of(a)!!.closestCommonSupertypeWith(parsed.of(b)!!).toString() }.getOrElse { "(threw ${it::class.simpleName})" }
            "${a.source} and ${b.source}: $common"
        }) { a, b ->
            val common = a.closestCommonSupertypeWith(b)
            !below(a, common) || !below(b, common)
        }.shouldBeNone()
    }

    "the closest common supertype may be a token where one of the types may be" {
        violations({ a, b -> "${a.source} and ${b.source}: ${parsed.of(a)!!.closestCommonSupertypeWith(parsed.of(b)!!)}" }) { a, b ->
            !a.closestCommonSupertypeWith(b).mayBeToken && (a.mayBeToken || b.mayBeToken)
        }.shouldBeNone()
    }

    "the intersection is below both types" {
        violations({ a, b ->
            val intersection = runCatching { parsed.of(a)!!.intersect(parsed.of(b)!!).toString() }.getOrElse { "(threw ${it::class.simpleName})" }
            "${a.source} and ${b.source}: $intersection"
        }) { a, b ->
            val intersection = a.intersect(b)
            !below(intersection, a) || !below(intersection, b)
        }.shouldBeNone()
    }
})
