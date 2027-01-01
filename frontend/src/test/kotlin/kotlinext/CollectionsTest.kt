package kotlinext

import io.kotest.core.spec.style.StringSpec
import io.kotest.matchers.shouldBe

class CollectionsTest : StringSpec() { init {
    "[1, 2, 3][0..0] == [1]" {
        listOf(1, 2, 3)[0..0] shouldBe listOf(1)
    }

    "[1, 2, 3][2..2] == [3]" {
        listOf(1, 2, 3)[2..2] shouldBe listOf(3)
    }


    "[1, 2, 3][0..1] == [1,2]" {
        listOf(1, 2, 3)[0..1] shouldBe listOf(1, 2)
    }
    "[1, 2, 3][0..2] == [1,2,3]" {
        listOf(1, 2, 3)[0..2] shouldBe listOf(1, 2, 3)
    }
}}