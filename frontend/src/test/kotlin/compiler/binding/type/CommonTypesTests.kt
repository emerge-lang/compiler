package compiler.compiler.binding.type

import compiler.binding.type.BoundIntersectionTypeReference.Companion.intersect
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty

/**
 * Tests [intersect] on [TypeGrid]: the intersection must remain a subtype of both types when the type parameters are
 * instantiated. `TypeSpaceOperationsTests` tests [intersect] and the closest common supertype without instantiating.
 */
class CommonTypesTests : FreeSpec({
    val types = TypeGrid.types

    "the instantiated intersection is a subtype of both instantiated types" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            types.flatMap { (aStr, a) ->
                types.mapNotNull { (bStr, b) ->
                    try {
                        val intersection = a.intersect(b).instantiateAllParameters(bindings)
                        val aInstance = a.instantiateAllParameters(bindings)
                        val bInstance = b.instantiateAllParameters(bindings)
                        intersection
                            .takeUnless { it.isSubtypeOf(aInstance) && it.isSubtypeOf(bInstance) }
                            ?.let { "$aStr, $bStr in $ctxStr: $it, of $aInstance and $bInstance" }
                    } catch (e: Exception) {
                        "$aStr, $bStr in $ctxStr: ${e::class.simpleName} ${e.message}"
                    }
                }
            }
        }.let { violations ->
            withClue(violations.joinToString("\n")) {
                violations.shouldBeEmpty()
            }
        }
    }
})
