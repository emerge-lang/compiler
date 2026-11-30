package compiler.compiler.ast

import compiler.ast.AtomCode
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

/**
 * The hashes of atoms must never change, see [AtomCode.hashOfSimpleName]. The expected values were computed
 * independently from the definition (polynomial rolling hash, start 1, factor 59, each code point and then their
 * count, modulo 2^32).
 */
class AtomCodeTest : FreeSpec({
    "the hash of the simple name" - {
        "of short names" {
            AtomCode.hashOfSimpleName("Red") shouldBe 29315923u
            AtomCode.hashOfSimpleName("Green") shouldBe 4148326163u
            AtomCode.hashOfSimpleName("Blue") shouldBe 1537264297u
            AtomCode.hashOfSimpleName("Unit") shouldBe 1767864027u
        }

        "of a name that overflows 32 bits" {
            AtomCode.hashOfSimpleName("LongAtomNameThatOverflows") shouldBe 3335849408u
        }

        "goes over code points, not UTF-16 units or bytes" {
            AtomCode.hashOfSimpleName("Café") shouldBe 1547078062u
        }
    }
})
