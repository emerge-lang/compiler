package compiler.compiler.negative

import compiler.diagnostic.AbstractInheritedFunctionNotImplementedDiagnostic
import compiler.diagnostic.TypeArgumentOutOfBoundsDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain

/**
 * Negative tests for sorting: [compiler.compiler.negative.SortingErrors] checks what the compiler rejects.
 * What it accepts and what that does at runtime is covered by the sorting integration test program.
 */
class SortingErrors : FreeSpec({
    "sorting" - {
        "sort requires the element type to be Comparable" {
            validateModule(
                """
                import emerge.std.collections.sort

                class NotComparable {
                    x: S32 = init
                }

                fn test() {
                    arr: mut Array<NotComparable> = [NotComparable(1), NotComparable(2)]
                    arr.sort()
                }
                """.trimIndent()
            ).shouldFind<ValueNotAssignableDiagnostic> {
                it.message shouldContain "Comparable"
            }
        }

        "NaturalOrder requires the type to be Comparable" {
            validateModule(
                """
                import emerge.core.NaturalOrder

                class NotComparable {
                    x: S32 = init
                }

                fn test() = NaturalOrder::<NotComparable>()
                """.trimIndent()
            ).shouldFind<TypeArgumentOutOfBoundsDiagnostic> {
                it.message shouldContain "Comparable"
            }
        }

        "a Comparator must implement compare" {
            validateModule(
                """
                import emerge.core.Comparator

                class ByNothing : Comparator<S32> {
                }
                """.trimIndent()
            ).shouldFind<AbstractInheritedFunctionNotImplementedDiagnostic> {
                it.functionToImplement.name shouldBe "compare"
            }
        }
    }
})
