package compiler.compiler.negative

import compiler.ast.ModifyingAssignmentStatement
import compiler.ast.expression.BinaryExpression
import compiler.binding.context.SoftwareContext
import compiler.diagnostic.AmbiguousInvocationDiagnostic
import compiler.diagnostic.BorrowedVariableCapturedDiagnostic
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.FunctionMissingAttributeDiagnostic
import compiler.diagnostic.IllegalAssignmentDiagnostic
import compiler.diagnostic.MutationInConditionDiagnostic
import compiler.diagnostic.NothrowViolationDiagnostic
import compiler.diagnostic.OperatorNotDeclaredDiagnostic
import compiler.diagnostic.SuperfluousSafeObjectTraversal
import compiler.diagnostic.UndefinedIdentifierDiagnostic
import compiler.diagnostic.UnresolvedMemberVariableDiagnostic
import compiler.diagnostic.UnsafeObjectTraversalDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.lexer.Operator
import compiler.parser.grammar.rule.MatchingResult
import compiler.parser.grammar.rule.matchAgainst
import io.github.tmarsteel.emerge.backend.api.ir.IrAssignmentStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrInvocationExpression
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldContain
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.collections.shouldNotContain
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf
import java.lang.reflect.Modifier
import java.util.Collections
import java.util.IdentityHashMap
import compiler.parser.grammar.AssignmentStatement as AssignmentStatementRule

private const val BOTH = """
    class Both {
        var n: S32 = 0
        operator fn addToSelf(self: mut _, operand: S32) -> Unit {
            set self.n = self.n + operand
        }
        operator fn plus(self: read _, operand: S32) -> own Both = Both()
        operator fn plus(self: read _, operand: String) -> own Both = Both()
    }
    class Holder {
        var both: mut Both = init
        final: mut Both = init
    }
"""

private fun Pair<SoftwareContext, Collection<Diagnostic>>.shouldOnlyFind(vararg types: Class<out Diagnostic>) {
    second.map { it::class.java.simpleName } .sorted().let { found ->
        if (found != types.map { it.simpleName }.sorted()) {
            throw AssertionError("expected ${types.map { it.simpleName }}, found:\n" + second.joinToString("\n") { it.toString() })
        }
    }
}

class ModifyingAssignmentTests : FreeSpec({
    /** names of the functions invoked, and the number of assignments, in the function `test` */
    fun effectsOfTest(code: String): Pair<List<String>, Int> {
        val nodes = Collections.newSetFromMap(IdentityHashMap<Any, Boolean>())
        val nodesInOrder = ArrayList<Any>()
        val validated = validateModule(code)
        validated.shouldOnlyFind()
        val module = validated.moduleBackendIrAssumingNoErrors()
        val body = module.packages.flatMap { it.functions }.flatMap { it.overloads }.single { it.canonicalName.simpleName == "test" }.body!!
        collectIrNodes(body, nodes, nodesInOrder)
        return Pair(
            nodesInOrder.filterIsInstance<IrInvocationExpression>().map { it.function.canonicalName.simpleName },
            nodesInOrder.filterIsInstance<IrAssignmentStatement>().size,
        )
    }

    "all operators on numbers" {
        validateModule("""
            fn test() -> S32 {
                var x: S32 = 1
                set x += 2
                set x -= 2
                set x *= 2 + 3
                set x /= 2
                set x &= 2
                set x |= 2
                return x
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "literals take the type of the target" {
        validateModule("""
            class H {
                var s: S64 = 0
            }
            fn test(h: mut H, arr: mut Array<U8>, i: UWord) {
                var x: S64 = 1
                set x += 3
                set x += 1 + 1
                set h.s -= 3
                set arr[0] += 1
                set arr[i] += 1
                set arr[i + 1] += 1
                set arr[$ - 1] += arr[$ - 2]
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "is a plain assignment without an in-place function" - {
        "needs a var" {
            validateModule("""
                fn test() {
                    x: S32 = 1
                    set x += 2
                }
            """.trimIndent())
                .shouldOnlyFind(IllegalAssignmentDiagnostic::class.java)
        }

        "the result has to fit the target" {
            validateModule("""
                class A {
                    operator fn plus(self, o: S32) -> S32 = o
                }
                fn test() {
                    var a: _ = A()
                    set a += 2
                }
            """.trimIndent())
                .shouldOnlyFind(ValueNotAssignableDiagnostic::class.java)
        }

        "in the constructor" {
            validateModule("""
                class A {
                    var n: S32 = 1
                    constructor {
                        set self.n += 2
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "with a getter and a setter" {
            effectsOfTest("""
                class A {
                    var _n: S32 = 0
                    get fn n(self) -> S32 = self._n
                    set fn n(self: mut _, v: S32) {
                        set self._n = v
                    }
                }
                fn make() -> mut A = A()
                fn test() {
                    set make().n += 2
                }
            """.trimIndent()).first.filter { it in setOf("make", "n", "plus") } shouldBe listOf("make", "n", "plus", "n")
        }
    }

    "in-place function is preferred without diagnostics" - {
        for ((description, code) in mapOf(
            "var" to "var x: mut Both = Both()\n set x += 1",
            "not a var" to "x: mut _ = Both()\n set x += 1",
            "own" to "x: own _ = Both()\n set x += 1",
            "member" to "h: mut _ = Holder(Both(), Both())\n set h.both += 1",
            "member that is not a var" to "h: mut _ = Holder(Both(), Both())\n set h.final += 1",
            "element" to "l: mut Array<mut Both> = [Both()]\n set l[0] += 1",
        )) {
            description {
                val (invoked, nAssignments) = effectsOfTest("$BOTH\nfn test() {\n$code\n}")
                invoked shouldContain "addToSelf"
                invoked shouldNotContain "plus"
                invoked shouldNotContain "setAtIndex"
                // the initialization of variables is not an assignment
                nAssignments shouldBe effectsOfTest("$BOTH\nfn test() {\n${code.substringBefore('\n')}\n}").second
            }
        }

        "falls back only if the operand doesn't fit" {
            val (invoked, _) = effectsOfTest("$BOTH\nfn test() {\nvar x: mut Both = Both()\nset x += \"a\"\n}")
            invoked shouldContain "plus"
            invoked shouldNotContain "addToSelf"
        }

        "the mutability of the target doesn't matter" - {
            for (mutability in listOf("read", "const")) {
                mutability {
                    validateModule("$BOTH\nfn test(p: $mutability Both) {\nvar x: $mutability Both = p\nset x += 1\n}")
                        .shouldOnlyFind(ValueNotAssignableDiagnostic::class.java)
                }
            }
        }

        "nullable target is an error" {
            validateModule("$BOTH\nfn test(p: mut Both?) {\nset p += 1\n}")
                .shouldOnlyFind(ValueNotAssignableDiagnostic::class.java)
        }

        "ambiguous in-place functions" {
            validateModule("""
                interface I {}
                interface J {}
                class IJ : I & J {}
                class A {
                    operator fn addToSelf(self: mut _, o: I) {}
                    operator fn addToSelf(self: mut _, o: J) {}
                }
                fn test(a: mut A) {
                    set a += IJ()
                }
            """.trimIndent())
                .shouldFind<AmbiguousInvocationDiagnostic>()
        }
    }

    "top-level functions" - {
        "in-place one is preferred over member and top-level plus" {
            effectsOfTest("""
                class A {
                    operator fn plus(self, o: S32) -> own A = A()
                }
                operator fn plus(self: A, o: String) -> own A = A()
                operator fn addToSelf(self: mut A, o: S32) {}
                fn test(a: mut A) {
                    set a += 1
                }
            """.trimIndent()).first shouldBe listOf("addToSelf")
        }

        "for another type is not considered" {
            effectsOfTest("""
                class A {
                    operator fn plus(self, o: S32) -> own A = A()
                }
                class B {}
                operator fn addToSelf(self: mut B, o: S32) {}
                fn test(p: A) {
                    var a: _ = p
                    set a += 1
                }
            """.trimIndent()).first shouldBe listOf("plus")
        }

        "is not considered if not imported" {
            validateModules(
                IntegrationTestModule.of("lib", """
                    package lib
                    export class A {
                        export nothrow constructor {}
                        export operator fn plus(self, o: S32) -> own A = A()
                    }
                    export operator fn addToSelf(self: mut A, o: S32) {}
                """.trimIndent()),
                IntegrationTestModule.of("app", """
                    package app
                    import lib.A
                    fn test(a: mut A) {
                        set a += 1
                    }
                """.trimIndent(), uses = setOf(CanonicalElementName.Package(listOf("lib")))),
            ).shouldOnlyFind(IllegalAssignmentDiagnostic::class.java)
        }
    }

    "missing operator modifier" - {
        "is reported if there is nothing else" {
            validateModule("""
                class A {
                    fn addToSelf(self: mut _, o: S32) {}
                }
                fn test(a: mut A) {
                    set a += 1
                }
            """.trimIndent())
                .shouldOnlyFind(FunctionMissingAttributeDiagnostic::class.java)
        }

        "function is not considered otherwise" {
            validateModule("""
                class A {
                    fn addToSelf(self: mut _, o: S32) {}
                    operator fn plus(self, o: S32) -> own A = A()
                }
                fn test() {
                    var a: _ = A()
                    set a += 1
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "getter that returns own" - {
        "regular function and setter are used" {
            effectsOfTest("""
                $BOTH
                class A {
                    get fn b(self) -> own Both = Both()
                    set fn b(self: mut _, v: own Both) {}
                }
                fn test(a: mut A) {
                    set a.b += 1
                }
            """.trimIndent()).first shouldBe listOf("b", "plus", "b")
        }

        "without a regular function" {
            validateModule("""
                class B {
                    operator fn addToSelf(self: mut _, o: S32) {}
                }
                class A {
                    get fn b(self) -> own B = B()
                    set fn b(self: mut _, v: own B) {}
                }
                fn test(a: mut A) {
                    set a.b += 1
                }
            """.trimIndent())
                .shouldOnlyFind(OperatorNotDeclaredDiagnostic::class.java)
        }
    }

    "errors are reported once" - {
        "operator not declared" {
            validateModule("fn test() {\nvar x: Bool = true\nset x += false\n}")
                .shouldOnlyFind(OperatorNotDeclaredDiagnostic::class.java)
        }
        "undefined target" {
            validateModule("fn test() {\nset x += 1\n}")
                .shouldOnlyFind(UndefinedIdentifierDiagnostic::class.java)
        }
        "undefined object" {
            validateModule("fn test() {\nset x.a += 1\n}")
                .shouldOnlyFind(UndefinedIdentifierDiagnostic::class.java)
        }
        "undefined member" {
            validateModule("class A {}\nfn test(a: mut A) {\nset a.x += 1\n}")
                .shouldOnlyFind(UnresolvedMemberVariableDiagnostic::class.java)
        }
        "immutable object" {
            validateModule("class A {\nvar x: S32 = 1\n}\nfn test(a: read A) {\nset a.x += 1\n}")
                .shouldOnlyFind(ValueNotAssignableDiagnostic::class.java)
        }
        "illegal target" {
            validateModule("fn f() -> S32 = 1\nfn test() {\nset f() += 1\n}")
                .shouldOnlyFind(IllegalAssignmentDiagnostic::class.java)
        }
        "element of a map is nullable" {
            validateModule("""
                import emerge.std.collections.HashMap
                fn test(m: mut HashMap<String, S32>) {
                    set m["a"] += 1
                }
            """.trimIndent()).second shouldHaveSize 1
        }
    }

    "null-safe" - {
        val o = "class O {\nvar m: S32 = 0\n}\n"
        "nullable object" {
            validateModule("$o fn test(o: mut O?) {\nset o?.m += o.m\n}")
                .shouldHaveNoDiagnostics()
        }
        "superfluous" {
            validateModule("$o fn test(o: mut O) {\nset o?.m += 1\n}")
                .shouldOnlyFind(SuperfluousSafeObjectTraversal::class.java)
        }
        "missing" {
            validateModule("$o fn test(o: mut O?) {\nset o.m += 1\n}")
                .shouldFind<UnsafeObjectTraversalDiagnostic>()
        }
    }

    "borrowed index captured by setAtIndex" {
        validateModule("""
            class K {}
            class A {
                operator fn getAtIndex(self, borrow k: read K) -> S32 = 1
                operator fn setAtIndex(self: mut _, capture k: read K, v: S32) {}
            }
            fn test(a: mut A, borrow k: read K) {
                set a[k] += 1
            }
        """.trimIndent())
            .shouldOnlyFind(BorrowedVariableCapturedDiagnostic::class.java)
    }

    "nothrow" {
        validateModule("""
            class A {
                operator fn addToSelf(self: mut _, o: S32) {}
            }
            nothrow fn test(a: mut A) {
                set a += 1
            }
        """.trimIndent())
            .shouldFind<NothrowViolationDiagnostic>()
            .second shouldHaveSize 1
    }

    "modifications in a condition are found" - {
        "assignment" {
            validateModule("fn test(c: Bool) {\nvar x: S32 = 1\nif (if c {\nset x += 1\n x > 5\n} else {\nfalse\n}) {}\n}")
                .shouldOnlyFind(MutationInConditionDiagnostic::class.java)
        }
        "in-place" {
            validateModule("$BOTH\nfn test(x: mut Both, c: Bool) {\nif (if c {\nset x += 1\n x.n > 5\n} else {\nfalse\n}) {}\n}")
                .shouldOnlyFind(MutationInConditionDiagnostic::class.java)
        }
    }

    "all of the right hand side is the operand" {
        val code = "set x *= a + b\n"
        val statement = matchAgainst(lexCode(code, addPackageDeclaration = false), AssignmentStatementRule)
            .shouldBeInstanceOf<MatchingResult.Success<Any>>().item
            .shouldBeInstanceOf<ModifyingAssignmentStatement>()
        statement.operatorToken.operator shouldBe Operator.TIMES_ASSIGNMENT
        statement.operandExpression.shouldBeInstanceOf<BinaryExpression>().operator.operatorElement shouldBe Operator.PLUS
    }

    "slices" {
        validateModule("""
            import emerge.core.range.UWordRange
            class A {
                operator fn slice(self, s: UWord, e: UWord) -> S32 = 1
                operator fn setAtIndex(self: mut _, r: UWordRange, v: S32) {}
            }
            fn test(a: mut A, i: UWord) {
                set a[i..<i + 1] += 1
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }
})

/** collects all the executables and expressions in [node], in order of execution as far as chunks are concerned; without landingpads */
private fun collectIrNodes(node: Any, visited: MutableSet<Any>, into: MutableList<Any>) {
    if (!visited.add(node)) {
        return
    }
    into.add(node)
    node.javaClass.methods
        .asSequence()
        .filter { it.parameterCount == 0 && !Modifier.isStatic(it.modifiers) && it.name.startsWith("get") }
        .filter { it.declaringClass.name.startsWith("io.github.tmarsteel.emerge.backend.api.ir.") || it.declaringClass == node.javaClass }
        .sortedBy { it.name }
        .forEach { getter ->
            getter.isAccessible = true
            when (val value = getter.invoke(node)) {
                is IrExecutable, is IrExpression -> collectIrNodes(value, visited, into)
                is Iterable<*> -> value.filter { it is IrExecutable || it is IrExpression }.forEach { collectIrNodes(it!!, visited, into) }
            }
        }
}
