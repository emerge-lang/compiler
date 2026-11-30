/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.compiler.ast.type

import compiler.binding.basetype.BoundBaseType
import compiler.compiler.negative.emptySoftwareContext
import compiler.compiler.negative.validateModule
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class BaseTypeTest : FreeSpec() { init {
    "Given a class hierarchy A; B: A; C : B" - {
        val swCtx = validateModule("""
            interface A {}
            interface B : A {}
            interface C : B {}
        """.trimIndent()).first

        val typeA = swCtx.getTestType("A")
        val typeB = swCtx.getTestType("B")
        val typeC = swCtx.getTestType("C")

        "then A is a subtype of A" {
            typeA.isSubtypeOf(typeA)
        }
        
        "Then B is a subtype of A" {
            typeB.isSubtypeOf(typeA)
        }
        "Then C is a subtype of A" {
            typeC.isSubtypeOf(typeA)
        }
        "Then B is a subtype of B" {
            typeB.isSubtypeOf(typeB)
        }
        "Then C is a subtype of B" {
            typeC.isSubtypeOf(typeB)
        }
        "Then C is a subtype of C" {
            typeA.isSubtypeOf(typeA)
        }
    }
    
    "Given a class hierarchy Z; A; B : A; C : A, D : B, E : B, F : A, Z; G: A, Z" - {
        val swCtx = validateModule("""
            interface Z {}
            interface A {}
            interface B : A {}
            interface C : A {}
            interface D : B {}
            interface E : B {}
            interface F : A & Z {}
            interface G : A & Z {}
        """.trimIndent())
            .first
        val typeA = swCtx.getTestType("A")
        val typeB = swCtx.getTestType("B")
        val typeC = swCtx.getTestType("C")
        val typeD = swCtx.getTestType("D")
        val typeE = swCtx.getTestType("E")
        val typeF = swCtx.getTestType("F")
        val typeG = swCtx.getTestType("G")

        "Then the closest common ancestor of" - {
            "B and A is A" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeB, typeA)) shouldBe typeA
                BoundBaseType.closestCommonSupertypeOf(listOf(typeA, typeB)) shouldBe typeA
            }

            "B and C is A" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeB, typeC)) shouldBe typeA
                BoundBaseType.closestCommonSupertypeOf(listOf(typeC, typeB)) shouldBe typeA
            }

            "D and E is B" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeD, typeE)) shouldBe typeB
                BoundBaseType.closestCommonSupertypeOf(listOf(typeE, typeD)) shouldBe typeB
            }

            "C and E is A" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeC, typeE)) shouldBe typeA
                BoundBaseType.closestCommonSupertypeOf(listOf(typeE, typeC)) shouldBe typeA
            }

            "F and G is Any" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeF, typeG)) shouldBe swCtx.any
                BoundBaseType.closestCommonSupertypeOf(listOf(typeG, typeF)) shouldBe swCtx.any
            }
        }
    }

    "Given types with more than one supertype: A; Z; F : A, Z; G : A, Z; H : Z; J : F, H; K : F, H; L : F, Z; M : F, Z" - {
        val swCtx = validateModule("""
            interface A {}
            interface Z {}
            interface F : A & Z {}
            interface G : A & Z {}
            interface H : Z {}
            interface J : F & H {}
            interface K : F & H {}
            interface L : F & Z {}
            interface M : F & Z {}
        """.trimIndent())
            .first
        val typeA = swCtx.getTestType("A")
        val typeZ = swCtx.getTestType("Z")
        val typeF = swCtx.getTestType("F")
        val typeG = swCtx.getTestType("G")
        val typeH = swCtx.getTestType("H")
        val typeJ = swCtx.getTestType("J")
        val typeK = swCtx.getTestType("K")
        val typeL = swCtx.getTestType("L")
        val typeM = swCtx.getTestType("M")

        "Then the minimal common supertypes of" - {
            "F and G are A and Z" {
                typeF.minimalCommonSupertypesWith(typeG) shouldBe listOf(typeA, typeZ)
                typeG.minimalCommonSupertypesWith(typeF) shouldBe listOf(typeA, typeZ)
            }

            "J and K are F and H, not their supertypes A and Z" {
                typeJ.minimalCommonSupertypesWith(typeK) shouldBe listOf(typeF, typeH)
                typeK.minimalCommonSupertypesWith(typeJ) shouldBe listOf(typeF, typeH)
            }

            "J and F is F" {
                typeJ.minimalCommonSupertypesWith(typeF) shouldBe listOf(typeF)
                typeF.minimalCommonSupertypesWith(typeJ) shouldBe listOf(typeF)
            }

            "F and an unrelated type is Any" {
                val unrelated = swCtx.s32
                typeF.minimalCommonSupertypesWith(unrelated) shouldBe listOf(swCtx.any)
            }
        }

        "Then the closest common ancestor of" - {
            "J and K is Any, because they have two unrelated supertypes in common" {
                BoundBaseType.closestCommonSupertypeOf(typeJ, typeK) shouldBe swCtx.any
            }

            "L and M is F: Z is a supertype of F, too" {
                BoundBaseType.closestCommonSupertypeOf(typeL, typeM) shouldBe typeF
                BoundBaseType.closestCommonSupertypeOf(typeM, typeL) shouldBe typeF
            }

            "J, K and L is F" {
                BoundBaseType.closestCommonSupertypeOf(listOf(typeJ, typeK, typeL)) shouldBe typeF
                BoundBaseType.closestCommonSupertypeOf(listOf(typeL, typeK, typeJ)) shouldBe typeF
            }
        }
    }

    "Nothing" - {
        val swCtx = emptySoftwareContext()
        "Nothing is subtype of all types" {
            swCtx.nothing.isSubtypeOf(swCtx.s32) shouldBe true
        }

        "no type is a subtype of nothing" {
            swCtx.s32.isSubtypeOf(swCtx.nothing) shouldBe false
        }

        "closest common supertype of any builtin type and Nothing is that builtin type" - {
            BoundBaseType.closestCommonSupertypeOf(swCtx.nothing, swCtx.s32) shouldBe swCtx.s32
            BoundBaseType.closestCommonSupertypeOf(swCtx.s32, swCtx.nothing) shouldBe swCtx.s32
        }
    }
}}