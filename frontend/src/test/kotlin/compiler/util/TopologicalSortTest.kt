package compiler.compiler.util

import compiler.util.CircularDependencyException
import compiler.util.sortedTopologically
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class TopologicalSortTest : FreeSpec({
    /** the strings are of the form `name` or `name:dependency,dependency` */
    fun sort(vararg elements: String) = elements.toList()
        .sortedTopologically { element, dependency -> dependency.substringBefore(':') in element.substringAfter(':', "").split(',') }
        .map { it.substringBefore(':') }

    "dependencies come first" {
        sort("a:b,c", "b:c", "c") shouldBe listOf("c", "b", "a")
    }

    "elements that don't depend on each other keep their order" {
        val elements = (1..50).map { "e$it" }
        sort(*elements.toTypedArray()) shouldBe elements
    }

    "circular dependency" {
        shouldThrow<CircularDependencyException> { sort("a:b", "b:a", "c") }
    }

    "an element that is given twice is rejected" {
        val a = "a"
        shouldThrow<IllegalArgumentException> { listOf(a, "b", a).sortedTopologically { _, _ -> false } }
            .message shouldBe "Cannot sort elements that are given more than once: a"
    }
})
