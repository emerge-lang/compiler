package compiler.compiler.negative

import compiler.diagnostic.InferredExportedTypeDiagnostic
import compiler.diagnostic.MutationInConditionDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain

class InferredExportedTypeTests : FreeSpec({
    "reported on" - {
        for ((name, code, inferredType) in listOf(
            Triple("top-level function", "export fn foo() = \"\"", "String"),
            Triple("member function", "export class C {\n export fn foo(self) = \"\"\n}", "String"),
            Triple("global variable", "export foo = 3", "S32"),
            Triple("member variable", "export class C {\n export foo = 3\n}", "S32"),
        )) {
            name {
                validateModule(code).shouldFind<InferredExportedTypeDiagnostic> {
                    it.message shouldContain "foo"
                    it.inferredType.toString() shouldContain inferredType
                }
            }
        }
    }

    "not reported on" - {
        for ((name, code) in listOf(
            "declared types" to """
                export fn foo() -> S32 = 3
                export bar: S32 = 3
                export class C {
                    export foo: S32 = 3
                    export bar: S32 = init
                    export fn baz(self) -> S32 = 3
                }
            """,
            "function with a block body, which returns Unit" to "export fn foo() {}",
            "elements that are not exported" to """
                fn foo() = 3
                private fn bar() = 3
                baz = 3
                class C {
                    foo = 3
                    fn bar(self) = 3
                }
            """,
            "members of a class that is not exported" to "class C {\n export foo = 3\n export fn bar(self) = 3\n}",
            "members the compiler adds" to "export atom A",
            "local variables" to "export fn foo() {\n bar = 3\n}",
        )) {
            name {
                validateModule(code.trimIndent()).shouldNotFind<InferredExportedTypeDiagnostic>()
            }
        }
    }

    "can be suppressed" {
        validateModule("""
            import emerge.core.annotations.*

            #[Suppress(InferredExportedType)]
            export fn foo() = 3
            #[Suppress(InferredExportedType)]
            export bar = 3
            export class C {
                #[Suppress(InferredExportedType)]
                export foo = 3
                #[Suppress(InferredExportedType)]
                export fn bar(self) = 3
            }
        """.trimIndent())
            .second.map { it.toString() } shouldBe emptyList()
    }

    "a Suppress on a function applies to the code in it, and only to the given warning" {
        val code = { suppressed: String -> """
            import emerge.core.annotations.*

            token class Counter {
                var n: S32 = 0
            }
            fn tick(borrow c: mut Counter) -> Bool {
                set c.n = c.n + 1
                return true
            }
            #[Suppress($suppressed)]
            fn foo(borrow c: mut Counter) {
                if tick(c) {
                }
            }
        """.trimIndent() }
        validateModule(code("SideEffectInCondition")).shouldNotFind<MutationInConditionDiagnostic>()
        validateModule(code("InferredExportedType")).shouldFind<MutationInConditionDiagnostic>()
    }
})
