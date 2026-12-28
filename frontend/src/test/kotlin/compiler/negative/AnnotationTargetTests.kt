package compiler.compiler.negative

import compiler.binding.BoundAnnotatedStatement
import compiler.binding.BoundDeclaredFunction
import compiler.binding.BoundExecutable
import compiler.binding.context.SoftwareContext
import compiler.diagnostic.AnnotationNotApplicableDiagnostic
import compiler.diagnostic.AnnotationNotInterpretableDiagnostic
import compiler.diagnostic.InvalidAnnotationMemberDiagnostic
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeSingleton
import io.kotest.matchers.collections.shouldContainExactlyInAnyOrder
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf

private fun SoftwareContext.statementsOfFunction(name: String): List<BoundExecutable<*>> {
    val fn = getPackage(CanonicalElementName.Package(listOf("testmodule")))!!
        .getTopLevelFunctionOverloadSetsBySimpleName(name).single().overloads.single() as BoundDeclaredFunction
    return (fn.body as BoundDeclaredFunction.Body.Full).code.statements
}

class AnnotationTargetTests : FreeSpec({
    "applicability" - {
        "class-only annotation on a function" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                #[Annotatable([ClassTarget])]
                class OnClass {}

                #[OnClass()]
                fn foo() {}
            """.trimIndent())
                .shouldFind<AnnotationNotApplicableDiagnostic> {
                    it.target shouldBe EmergeConstants.CoreModule.Annotations.FUNCTION_TARGET
                    it.allowedTargets shouldBe setOf(EmergeConstants.CoreModule.Annotations.CLASS_TARGET)
                }
        }

        "class-only annotation on a class" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                #[Annotatable([ClassTarget])]
                class OnClass {}

                #[OnClass()]
                class Foo {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "multiple targets" {
            validateModule("""
                import emerge.core.annotations.*
                #[Annotatable([ClassTarget, FunctionTarget, ParameterTarget, GlobalVariableTarget])]
                class Anno {}

                #[Anno()]
                class Foo {
                    #[Anno()]
                    fn bar(self, #[Anno()] p: S32) {}
                }

                #[Anno()]
                x: S32 = 3
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "empty list of targets" {
            validateModule("""
                #[Annotatable([])]
                class Anno {}

                #[Anno()]
                class Foo {}
            """.trimIndent())
                .shouldFind<AnnotationNotApplicableDiagnostic> {
                    it.allowedTargets shouldBe emptySet()
                }
        }

        "function-only annotation on a statement" {
            validateModule("""
                import emerge.core.annotations.FunctionTarget
                #[Annotatable([FunctionTarget])]
                class OnFn {}

                fn foo() {
                    #[OnFn()]
                    x = 3
                }
            """.trimIndent())
                .shouldFind<AnnotationNotApplicableDiagnostic> {
                    it.target shouldBe EmergeConstants.CoreModule.Annotations.STATEMENT_TARGET
                }
        }

        "annotation returned by a function is checked, too" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                #[Annotatable([ClassTarget])]
                class OnClass {}

                fn mk() -> const OnClass = OnClass()

                #[mk()]
                fn foo() {}
            """.trimIndent())
                .shouldFind<AnnotationNotApplicableDiagnostic>()
        }

        "interface vs class vs atom" - {
            "Annotatable on an interface" {
                validateModule("""
                    import emerge.core.annotations.ClassTarget
                    #[Annotatable([ClassTarget])]
                    interface Foo {}
                """.trimIndent())
                    .shouldFind<AnnotationNotApplicableDiagnostic> {
                        it.target shouldBe EmergeConstants.CoreModule.Annotations.INTERFACE_TARGET
                    }
            }

            "Annotatable on an atom, used as marker annotation" {
                validateModule("""
                    import emerge.core.annotations.FunctionTarget
                    #[Annotatable([FunctionTarget])]
                    atom Marker

                    #[Marker]
                    fn foo() {}
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "class-only annotation on an atom" {
                validateModule("""
                    import emerge.core.annotations.ClassTarget
                    #[Annotatable([ClassTarget])]
                    class OnClass {}

                    #[OnClass()]
                    atom A
                """.trimIndent())
                    .shouldFind<AnnotationNotApplicableDiagnostic> {
                        it.target shouldBe EmergeConstants.CoreModule.Annotations.ATOM_TARGET
                    }
            }
        }

        "constructor" - {
            "applicable" {
                validateModule("""
                    import emerge.core.annotations.ConstructorTarget
                    #[Annotatable([ConstructorTarget])]
                    class OnCtor {}

                    class Foo {
                        #[OnCtor()]
                        nothrow constructor {}
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "not applicable" {
                validateModule("""
                    import emerge.core.annotations.FunctionTarget
                    #[Annotatable([FunctionTarget])]
                    class OnFn {}

                    class Foo {
                        #[OnFn()]
                        nothrow constructor {}
                    }
                """.trimIndent())
                    .shouldFind<AnnotationNotApplicableDiagnostic> {
                        it.target shouldBe EmergeConstants.CoreModule.Annotations.CONSTRUCTOR_TARGET
                    }
            }
        }

        "Suppress on a function, a global and a member variable" {
            validateModule("""
                import emerge.core.annotations.*
                #[Suppress(SideEffectInCondition)]
                fn foo() {}
                #[Suppress(SideEffectInCondition)]
                bar: S32 = 3
                class Baz {
                    #[Suppress(SideEffectInCondition)]
                    x: S32 = 3
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "Suppress on a class" {
            validateModule("""
                import emerge.core.annotations.*
                #[Suppress(SideEffectInCondition)]
                class Foo {}
            """.trimIndent())
                .shouldFind<AnnotationNotApplicableDiagnostic>()
        }
    }

    "interpretability" - {
        "Suppress returned by a function" {
            validateModule("""
                import emerge.core.annotations.*
                fn mkSuppress() -> const Suppress = Suppress(SideEffectInCondition)
                fn foo() {
                    #[mkSuppress()]
                    x = 3
                }
            """.trimIndent())
                .shouldFind<AnnotationNotInterpretableDiagnostic> {
                    it.annotationType shouldBe EmergeConstants.CoreModule.Annotations.SUPPRESS_TYPE_NAME
                }
        }

        "Suppress with a variable argument" {
            validateModule("""
                import emerge.core.annotations.*
                W: CompilerWarning = SideEffectInCondition
                fn foo() {
                    #[Suppress(W)]
                    x = 3
                }
            """.trimIndent())
                .shouldFind<AnnotationNotInterpretableDiagnostic>()
        }

        "Annotatable with a variable argument" {
            validateModule("""
                import emerge.core.annotations.*
                TARGETS: const Array<AnnotationTarget> = [ClassTarget]
                #[Annotatable(TARGETS)]
                class Foo {}
            """.trimIndent())
                .shouldFind<AnnotationNotInterpretableDiagnostic> {
                    it.annotationType shouldBe EmergeConstants.CoreModule.ANNOTATABLE_TYPE_NAME
                }
        }

        "Suppress yields the suppressed diagnostic types" {
            val swCtx = validateModule("""
                import emerge.core.annotations.*
                fn foo() {
                    #[Suppress(SideEffectInCondition)]
                    x = 3
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
                .first

            val statement = swCtx.statementsOfFunction("foo").single().shouldBeInstanceOf<BoundAnnotatedStatement>()
            statement.annotations.suppressedDiagnosticTypes shouldBe setOf(EmergeConstants.CoreModule.Annotations.SIDE_EFFECT_IN_CONDITION_WARNING_NAME)
        }
    }

    "annotation members" - {
        "atom, union of atoms and const arrays are allowed" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                atom A
                atom B
                typealias AOrB = A | B

                #[Annotatable([ClassTarget])]
                class Anno {
                    a: A = init
                    aOrB: AOrB = init
                    list: const Array<AOrB> = init
                    ns: const Array<S32> = init
                }

                #[Anno(A, B, [A, B], [1, 2])]
                class Foo {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "mutable array" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                #[Annotatable([ClassTarget])]
                class Anno {
                    ns: mut Array<S32> = init
                }
            """.trimIndent())
                .shouldFind<InvalidAnnotationMemberDiagnostic>()
        }

        "union with a non-atom" {
            validateModule("""
                import emerge.core.annotations.ClassTarget
                atom A
                #[Annotatable([ClassTarget])]
                class Anno {
                    x: A | S32 = init
                }
            """.trimIndent())
                .shouldFind<InvalidAnnotationMemberDiagnostic>()
        }
    }

    "statements" - {
        "annotation in front of a local variable declaration belongs to the statement" {
            val swCtx = validateModule("""
                import emerge.core.annotations.StatementTarget
                #[Annotatable([StatementTarget])]
                class OnStmt {}

                fn foo() {
                    #[OnStmt()]
                    x = 3
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
                .first

            val statement = swCtx.statementsOfFunction("foo").single().shouldBeInstanceOf<BoundAnnotatedStatement>()
            statement.annotations.annotations.shouldBeSingleton()
        }

        "annotated expression as the value of a code chunk" {
            validateModule("""
                import emerge.core.annotations.StatementTarget
                #[Annotatable([StatementTarget])]
                class OnStmt {}

                fn foo(p: Bool) -> S32 {
                    x = if p {
                        #[OnStmt()]
                        3
                    } else {
                        4
                    }
                    return x
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "multiple annotations on one statement" {
            val swCtx = validateModule("""
                import emerge.core.annotations.StatementTarget
                #[Annotatable([StatementTarget])]
                class A {}
                #[Annotatable([StatementTarget])]
                class B {}

                fn foo() {
                    #[A()]
                    #[B()]
                    x = 3
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
                .first

            val statement = swCtx.statementsOfFunction("foo").single().shouldBeInstanceOf<BoundAnnotatedStatement>()
            statement.annotations.annotations.map { it.type.toString() } shouldContainExactlyInAnyOrder listOf("own testmodule.A", "own testmodule.B")
        }
    }
})
