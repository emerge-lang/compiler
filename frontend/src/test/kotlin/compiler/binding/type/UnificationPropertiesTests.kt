package compiler.compiler.binding.type

import compiler.compiler.negative.useValidModule
import io.kotest.assertions.withClue
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeIn
import io.kotest.matchers.shouldBe
import java.util.concurrent.atomic.AtomicReference

/**
 * Tests the subtyping of the frontend (unify) on the types of [TypeGrid]: it must be reflexive and transitive,
 * survive instantiating type parameters within their bounds, and always terminate. `TypeSpaceTests` checks the first
 * three on generated types.
 */
class UnificationPropertiesTests : FreeSpec({
    val types = TypeGrid.types

    /** `isSubtype[i][j]` is whether `types[i]` is a subtype of `types[j]`; `null` if unify threw */
    val isSubtype: List<List<Boolean?>> = types.map { (_, a) ->
        types.map { (_, b) ->
            try {
                a.isSubtypeOf(b)
            } catch (e: Exception) {
                null
            }
        }
    }

    "unify doesn't throw" {
        types.indices.flatMap { i ->
            types.indices.mapNotNull { j ->
                if (isSubtype[i][j] != null) null else {
                    val e = runCatching { types[i].second.isSubtypeOf(types[j].second) }.exceptionOrNull()
                    "${types[i].first} to ${types[j].first}: ${e?.let { it::class.simpleName + " " + it.message }}"
                }
            }
        }.shouldBeNone()
    }

    "subtyping is reflexive" {
        types.indices
            .filter { isSubtype[it][it] != true }
            .map { types[it].first }
            .shouldBeNone()
    }

    "subtyping is transitive" {
        types.indices.flatMap { i ->
            types.indices.filter { isSubtype[i][it] == true }.flatMap { j ->
                types.indices
                    .filter { k -> isSubtype[j][k] == true && isSubtype[i][k] == false }
                    .map { k -> "${types[i].first} is a subtype of ${types[j].first}, that of ${types[k].first}, but not ${types[i].first} of ${types[k].first}" }
            }
        }.shouldBeNone()
    }

    "the instantiations bind the type parameters within their bounds" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            TypeGrid.ctxBounds.mapNotNull { (parameter, bound) ->
                val value = TypeGrid.swCtx.parseTypeIn("Ctx", parameter).instantiateAllParameters(bindings)
                val boundInstance = TypeGrid.swCtx.parseTypeIn("Ctx", bound).instantiateAllParameters(bindings)
                "in $ctxStr: $parameter = $value, not within $boundInstance".takeUnless { value.isSubtypeOf(boundInstance) }
            }
        }.shouldBeNone()
    }

    "subtyping holds for all instantiations of the type parameters" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            val instances = types.map { (_, t) -> runCatching { t.instantiateAllParameters(bindings) } }
            types.indices.flatMap { i ->
                types.indices.filter { isSubtype[i][it] == true }.mapNotNull { j ->
                    val a = instances[i].getOrNull()
                    val b = instances[j].getOrNull()
                    val result = if (a == null || b == null) null else runCatching { a.isSubtypeOf(b) }.getOrNull()
                    if (result == true) null else
                        "in $ctxStr: ${types[i].first} is a subtype of ${types[j].first}, but $a is not a subtype of $b" +
                            if (result == null) " (threw)" else ""
                }
            }
        }.shouldBeNone()
    }

    "unify finishes" - {
        // inheritance that is recursive through type arguments, but not expansive as defined in ExpansiveInheritance.kt
        val swCtx = useValidModule("""
            interface A {}
            interface Ord<T> {}
            interface Cn<T> {}
            class K : Cn<Cn<in K>> {}
            class L<T> : Ord<L<T>> {}
            class S : Ord<Ord<in S>> {}
            class Ctx<F : Ord<in F>, G : Cn<in G>> {}
        """.trimIndent())

        val queries = listOf(
            // the example from Kennedy and Pierce: to decide whether K is a subtype of Cn<in K>, a naive algorithm
            // has to decide exactly that again
            "K" to "Cn<in K>",
            "K" to "Cn<in Cn<in K>>",
            "Cn<Cn<in K>>" to "Cn<in K>",
            "Cn<in K>" to "K",
            "S" to "Ord<in S>",
            "S" to "Ord<in Ord<in S>>",
            "L<L<A>>" to "Ord<in L<L<A>>>",
            "L<A>" to "Ord<out L<A>>",
            "F" to "Ord<in F>",
            "G" to "Cn<in G>",
            "G" to "Cn<in Cn<in G>>",
            "K" to "G",
            "Cn<in K>" to "Cn<in G>",
        )

        "a goal that comes back to itself fails" {
            for ((assignee, target) in listOf("K" to "Cn<in K>", "Cn<Cn<in K>>" to "Cn<in K>", "S" to "Ord<in S>")) {
                withClue("$assignee to $target") {
                    swCtx.parseTypeIn("Ctx", assignee).isSubtypeOf(swCtx.parseTypeIn("Ctx", target)) shouldBe false
                }
            }
        }

        for ((assignee, target) in queries) {
            "$assignee to $target" {
                val a = swCtx.parseTypeIn("Ctx", assignee)
                val t = swCtx.parseTypeIn("Ctx", target)
                val outcome = AtomicReference<String>()
                val thread = Thread {
                    outcome.set(try {
                        if (a.isSubtypeOf(t)) "subtype" else "not a subtype"
                    } catch (e: StackOverflowError) {
                        "stack overflow"
                    } catch (e: Throwable) {
                        "${e::class.simpleName} ${e.message}"
                    })
                }
                thread.isDaemon = true
                thread.start()
                thread.join(10_000)
                val result = outcome.get() ?: "didn't finish within 10s"
                "$assignee to $target: $result" shouldBeIn listOf("subtype", "not a subtype").map { "$assignee to $target: $it" }
            }
        }
    }
})
