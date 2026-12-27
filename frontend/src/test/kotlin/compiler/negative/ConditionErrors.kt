package compiler.compiler.negative

import compiler.diagnostic.ConditionNotBooleanDiagnostic
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.MissingElseBranchDiagnostic
import compiler.diagnostic.MutationInConditionDiagnostic
import compiler.diagnostic.SideEffectInShortCircuitedOperandDiagnostic
import compiler.diagnostic.UnparenthesizedConditionDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.lexer.Keyword
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class ConditionErrors : FreeSpec({
    "if" - {
        "if on non-Bool" {
            validateModule("""
                fn test() {
                    if 3 {
                    
                    }
                }
            """.trimIndent())
                .shouldFind<ConditionNotBooleanDiagnostic>()
        }

        "condition without parentheses, all on a single line" - {
            fun validate(ifExpression: String) = validateModule("""
                fn a() -> Bool = true
                fn test() {
                    x = $ifExpression
                }
            """.trimIndent())

            for (ifExpression in listOf(
                "if a() 3 else 4",
                "if not a() 3 else 4",
                // parentheses around a part of the condition don't help
                "if (a()) or a() 3 else 4",
                "if (a()) 3 else if a() 4 else 5",
            )) {
                "reported: $ifExpression" {
                    validate(ifExpression).shouldFind<UnparenthesizedConditionDiagnostic> {
                        it.severity shouldBe Diagnostic.Severity.INFO
                    }
                }
            }

            for (ifExpression in listOf(
                "if (a()) 3 else 4",
                "if (a() or a()) 3 else 4",
                // the brace shows where the condition ends
                "if a() {} else {}",
                "if a()\n 3\n else\n 4",
                "when {\n a() -> 3\n else -> 4\n }",
            )) {
                "not reported: ${ifExpression.replace("\n", "\\n")}" {
                    validate(ifExpression).shouldNotFind<UnparenthesizedConditionDiagnostic>()
                }
            }
        }

        "if without else" - {
            "as a value" {
                validateModule("""
                    fn test(p: Bool) -> S32 {
                        x: S32 = if (p) 1
                        return x
                    }
                """.trimIndent())
                    .shouldFind<MissingElseBranchDiagnostic> {
                        it.keyword.keyword shouldBe Keyword.IF
                    }
            }

            "as a value of inferred type" {
                validateModule("""
                    fn test(p: Bool) {
                        x = if p {
                            1
                        }
                    }
                """.trimIndent())
                    .shouldFind<MissingElseBranchDiagnostic>()
            }

            "as a value in an else-if chain" {
                validateModule("""
                    fn test(p: Bool, q: Bool) -> S32 = if (p) 1 else if (q) 2
                """.trimIndent())
                    .shouldFind<MissingElseBranchDiagnostic>()
            }

            "as a Unit value" {
                validateModule("""
                    intrinsic fn sideEffect()
                    fn test(p: Bool) = if (p) sideEffect()
                    fn test2(p: Bool) {
                        x: Unit = if (p) sideEffect()
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "as a statement" {
                validateModule("""
                    intrinsic fn compute() -> S32
                    fn test(p: Bool) -> S32 {
                        if (p) compute()
                        if p {
                            return 1
                        }
                        return 0
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "if containing mutation" - {
            "token used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        if modify(counter) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token reached through a field, used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    token class Holder {
                        counter: mut Counter = init
                    }
                    fn test(borrow holder: mut Holder) {
                        if modify(holder.counter) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token used as read" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn check(borrow c: read Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        if check(counter) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "token created inside the condition" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test() {
                        if modify(Counter()) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "local" {
                validateModule("""
                    class Box {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(p: mut Box) -> Bool
                    fn test() {
                        var localBox = Box()
                        if modify(localBox) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }
        }
    }

    "while" - {
        "while on non-bool" {
            validateModule("""
                fn test() {
                    while 3 {
                    }
                }
            """.trimIndent())
                .shouldFind<ConditionNotBooleanDiagnostic>()
        }

        "while containing mutation" - {
            "token used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        while modify(counter) {
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token reached through a field, used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    token class Holder {
                        counter: mut Counter = init
                    }
                    fn test(borrow holder: mut Holder) {
                        while modify(holder.counter) {
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token used as read" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn check(borrow c: read Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        while check(counter) {
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "token created inside the condition" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test() {
                        while modify(Counter()) {
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "local" {
                validateModule("""
                    class Box {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(p: mut Box) -> Bool
                    fn test() {
                        var localBox = Box()
                        while modify(localBox) {
                            
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }
        }
    }

    "do-while" - {
        "do-while on non-bool" {
            validateModule("""
                fn test() {
                    do {
                    } while 3
                }
            """.trimIndent())
                .shouldFind<ConditionNotBooleanDiagnostic>()
        }

        "do-while containing mutation" - {
            "token used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        do {
                        } while modify(counter)
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token reached through a field, used as mut" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    token class Holder {
                        counter: mut Counter = init
                    }
                    fn test(borrow holder: mut Holder) {
                        do {
                        } while modify(holder.counter)
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }

            "token used as read" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn check(borrow c: read Counter) -> Bool
                    fn test(borrow counter: mut Counter) {
                        do {
                        } while check(counter)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "token created inside the condition" {
                validateModule("""
                    token class Counter {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(borrow c: mut Counter) -> Bool
                    fn test() {
                        do {
                        } while modify(Counter())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "local" {
                validateModule("""
                    class Box {
                        var n: S32 = 0
                    }
                    intrinsic fn modify(p: mut Box) -> Bool
                    fn test() {
                        var localBox = Box()
                        do {
                            
                        } while modify(localBox)
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }
        }
    }

    "reading through a function that passes on the mutability" - {
        val declarations = """
            class Foo {
                var x: S32 = 0
            }
            class Bar {
                foo: own _ = Foo()
                fn same<^m>(capture self: ^m _) -> ^m Bar = self
                fn getFoo<^m>(self: ^m _) -> ^m Foo = self.foo
                get fn gotten<^m>(self: ^m _) -> ^m Foo = self.foo
            }
            intrinsic fn modify(borrow f: mut Foo) -> Bool
            intrinsic fn modifyAll(borrow a: mut Array<mut Foo>) -> Bool
        """.trimIndent()

        listOf(
            "member function" to "obj.getFoo().x > 1",
            "getter" to "obj.gotten.x > 1",
            "type parameter" to "array[0..<1].size > 1",
            "nested" to "obj.same().getFoo().x > 1",
        ).forEach { (name, condition) ->
            "$name, only read from" {
                validateModule("""
                    $declarations
                    fn test(capture array: mut Array<mut Foo>) {
                        obj: mut _ = Bar()
                        if $condition {
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        listOf(
            "member function" to "modify(obj.getFoo())",
            "getter" to "modify(obj.gotten)",
            "type parameter" to "modifyAll(array[0..<1])",
            "nested" to "modify(obj.same().getFoo())",
        ).forEach { (name, condition) ->
            "$name, result is modified" {
                validateModule("""
                    $declarations
                    fn test(capture array: mut Array<mut Foo>) {
                        obj: mut _ = Bar()
                        if $condition {
                        }
                    }
                """.trimIndent())
                    .shouldFind<MutationInConditionDiagnostic>()
            }
        }

        "elements of collections" {
            validateModule("""
                import emerge.std.collections.ArrayList

                $declarations
                fn test(borrow array: mut Array<mut Foo>, borrow list: mut ArrayList<mut Foo>) {
                    if array[0].x > 1 {
                    }
                    if list[0].x > 1 {
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "suppressing mutation in condition" - {
        val declarations = """
            import emerge.core.annotations.*
            token class Counter {
                var n: S32 = 0
            }
            intrinsic fn modify(borrow c: mut Counter) -> Bool
        """.trimIndent()

        "on if" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) {
                    #[Suppress(SideEffectInCondition)]
                    if modify(counter) {
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "on while" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) {
                    #[Suppress(SideEffectInCondition)]
                    while modify(counter) {
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "on do-while" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) {
                    #[Suppress(SideEffectInCondition)]
                    do {
                    } while modify(counter)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "on a variable declaration initialized with an if" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) -> S32 {
                    #[Suppress(SideEffectInCondition)]
                    x = if (modify(counter)) 1 else 2
                    return x
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "covers nested code" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter, p: Bool) {
                    #[Suppress(SideEffectInCondition)]
                    while p {
                        if modify(counter) {
                        }
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "does not affect the next statement" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) {
                    #[Suppress(SideEffectInCondition)]
                    if modify(counter) {
                    }
                    if modify(counter) {
                    }
                }
            """.trimIndent())
                // exactly one: the second if
                .shouldFind<MutationInConditionDiagnostic>()
        }

        "errors are still reported" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter) {
                    #[Suppress(SideEffectInCondition)]
                    if modify(counter) {
                        x: S32 = true
                    }
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
                .shouldNotFind<MutationInConditionDiagnostic>()
        }

        "does not suppress side effects in a short-circuited operand" {
            validateModule("""
                $declarations
                fn test(borrow counter: mut Counter, p: Bool) {
                    #[Suppress(SideEffectInCondition)]
                    if p and modify(counter) {
                    }
                }
            """.trimIndent())
                .shouldFind<SideEffectInShortCircuitedOperandDiagnostic>()
        }
    }
})
