package compiler.compiler.negative

import compiler.ast.type.TypeMutability
import compiler.diagnostic.BorrowedVariableCapturedDiagnostic
import compiler.diagnostic.ExtendingOwnershipOverrideDiagnostic
import compiler.diagnostic.FreezingInLoopDiagnostic
import compiler.diagnostic.FrozenVariableUsedAsMutableDiagnostic
import compiler.diagnostic.LifetimeEndingCaptureInLoopDiagnostic
import compiler.diagnostic.SimultaneousIncompatibleBorrowsDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.VariableUsedAfterLifetimeDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class BorrowAndLifetimeErrors : FreeSpec({
    "initializing a variable ends the lifetime" - {
        "use by reading a raw member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() -> S32 {
                    v: own _ = Test()
                    v2: mut _ = v
                    return v.m
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }

        "use by reading a virtual member" {
            validateModule("""
                class Test {
                    get fn m(self) -> S32
                }
                fn test() -> S32 {
                    v: own _ = Test()
                    v2: mut _ = v
                    return v.m
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }

        "use by writing a raw member" {
            validateModule("""
                class Test {
                    var m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    v2: mut _ = v
                    set v.m = 1
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }

        "use by writing a virtual member" {
            validateModule("""
                class Test {
                    set fn m(self: mut _, v: S32)
                }
                fn test() {
                    v: own _ = Test()
                    v2: mut _ = v
                    set v.m = 1
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }

        "use by return" {
            validateModule("""
                class Test {}
                fn test() -> const Test {
                    v: own _ = Test()
                    v2: mut _ = v
                    return v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }
    }

    "assigning to a variable ends the lifetime" {
        validateModule("""
            class Test {}
            fn test() -> Test {
                var v2: mut _ = Test()
                v: own _ = Test()
                set v2 = v
                return v
            }
        """.trimIndent())
            .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                it.variable.name.value shouldBe "v"
                it.lifetimeEndedMaybe shouldBe false
            }
    }

    "passing to capturing function parameter ends lifetime" {
        validateModule("""
            class Test {}
            fn test() -> Test {
                v: own _ = Test()
                captureValue(v)
                return v
            }
            fn captureValue(p: mut Test) {}
        """.trimIndent())
            .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                it.variable.name.value shouldBe "v"
                it.lifetimeEndedMaybe shouldBe false
            }
    }

    "capture by an invocation argument takes effect when the function is invoked" - {
        "reading a member in a later argument" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    captureValue(v, v.m)
                }
                fn captureValue(p: mut Test, n: S32) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "reading a member in an argument, after capture by the receiver" {
            validateModule("""
                class Test {
                    m: S32 = 0
                    fn captureSelf(capture self: const _, n: S32) {}
                }
                fn test() {
                    v: own _ = Test()
                    v.captureSelf(v.m)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "reading a member in a nested invocation in a later argument" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    captureValue(v, v.m + 1)
                }
                fn captureValue(p: mut Test, n: S32) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "reading a member in an earlier argument" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    captureValue(v.m, v)
                }
                fn captureValue(n: S32, p: const Test) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "reading a member in an earlier statement" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    n = v.m
                    captureValue(v)
                }
                fn captureValue(p: mut Test) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "capturing again in a later argument" {
            validateModule("""
                class Test {}
                fn test() {
                    v: own _ = Test()
                    captureValue(v, v)
                }
                fn captureValue(p1: mut Test, p2: mut Test) {}
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "borrowing in a later argument" {
            validateModule("""
                class Test {}
                fn test() {
                    v: own _ = Test()
                    captureValue(v, v)
                }
                fn captureValue(p1: mut Test, borrow p2: read Test) {}
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "reading a member after a nested invocation captured" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() {
                    v: own _ = Test()
                    takeTwo(captureValue(v), v.m)
                }
                fn captureValue(p: mut Test) -> S32 = 0
                fn takeTwo(a: S32, b: S32) {}
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "reading a member after the invocation" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                fn test() -> S32 {
                    v: own _ = Test()
                    captureValue(v, 1)
                    return v.m
                }
                fn captureValue(p: mut Test, n: S32) {}
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }
    }

    "branching" - {
        "lifetime ended in then-only if" {
            validateModule("""
                class Test {}
                fn captureValue(p: Test) {}
                fn test(cond: Bool) {
                    v: own _ = Test()
                    if (cond) {
                        v2: mut _ = v
                    }
                    captureValue(v)
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe true
                }
        }

        "lifetime ended in one branch of if" {
            validateModule("""
                class Test {}
                fn captureValue(p: Test) {}
                fn test(cond: Bool) {
                    v: own _ = Test()
                    if (cond) {
                        v2: mut _ = v
                    } else {
                    }
                    captureValue(v)
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe true
                }
        }

        "lifetime ended in both branches of if" {
            validateModule("""
                class Test {}
                fn captureValue(p: Test) {}
                fn test(cond: Bool) {
                    v: own _ = Test()
                    if (cond) {
                        v2: mut _ = v
                    } else {
                        v3: mut _ = v
                    }
                    captureValue(v)
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                    it.lifetimeEndedMaybe shouldBe false
                }
        }
    }

    "loops" - {
        "capturing own in while loop" {
            validateModule("""
                class C {}
                fn test(p: own C) {
                    while true {
                        captureValue(p)
                    }
                }
                intrinsic fn captureValue(p: mut Any)
            """.trimIndent())
                .shouldFind<LifetimeEndingCaptureInLoopDiagnostic>()
        }

        "capturing own in foreach loop" {
            validateModule("""
                class C {}
                fn test(p: own C, l: Array<S32>) {
                    foreach e in l {
                        captureValue(p)
                    }
                }
                intrinsic fn captureValue(p: mut Any)
            """.trimIndent())
                .shouldFind<LifetimeEndingCaptureInLoopDiagnostic>()
        }
    }

    "borrowed variable cannot be captured" - {
        "capture by passing to a capturing function parameter" {
            validateModule("""
                class Test {}
                fn captureValue(p1: Test) {}
                fn test(borrow p2: Test) {
                    captureValue(p2)
                }
            """.trimIndent())
                .shouldFind<BorrowedVariableCapturedDiagnostic> {
                    it.variable.name.value shouldBe "p2"
                }

            validateModule("""
                class Dummy {}
                class Test {
                    fn captureValue(self, p1: Dummy) {}
                    fn test(self, borrow p2: Dummy) {
                        self.captureValue(p2)
                    }
                }
            """.trimIndent())
                .shouldFind<BorrowedVariableCapturedDiagnostic> {
                    it.variable.name.value shouldBe "p2"
                }
        }

        "capture by initializing a variable" {
            validateModule("""
                class Test {}
                fn test(borrow p2: Test) {
                    p3 = p2
                }
            """.trimIndent())
                .shouldFind<BorrowedVariableCapturedDiagnostic> {
                    it.variable.name.value shouldBe "p2"
                }
        }

        "capture by assigning to a variable" {
            validateModule("""
                class Test {}
                fn test(borrow p2: Test) {
                    v = p2
                }
            """.trimIndent())
                .shouldFind<BorrowedVariableCapturedDiagnostic> {
                    it.variable.name.value shouldBe "p2"
                }
        }

        enumValues<TypeMutability>().forEach { mutability ->
            "capture of a borrowed $mutability parameter by passing to a capturing function parameter" {
                validateModule("""
                    class Test {}
                    fn captureValue(p1: ${mutability.keyword.text} Test) {}
                    fn test(borrow p2: ${mutability.keyword.text} Test) {
                        captureValue(p2)
                    }
                """.trimIndent())
                    .shouldFind<BorrowedVariableCapturedDiagnostic> {
                        it.variable.name.value shouldBe "p2"
                    }
            }

            "capture of a borrowed $mutability parameter by initializing a variable" {
                validateModule("""
                    class Test {}
                    fn test(borrow p2: ${mutability.keyword.text} Test) {
                        p3: ${mutability.keyword.text} Test = p2
                    }
                """.trimIndent())
                    .shouldFind<BorrowedVariableCapturedDiagnostic> {
                        it.variable.name.value shouldBe "p2"
                    }
            }
        }
    }

    "own value can be borrowed both mutably and immutably" {
        validateModule("""
            class Test {
                m: S32 = 0
            }
            fn borrowMut(borrow p1: mut Test) {}
            fn borrowImm(borrow p2: const Test) {}
            fn test() -> Test {
                v: own _ = Test()
                borrowMut(v)
                borrowImm(v)
                return v
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "derived value usage is irrelevant" - {
        "capturing value derived from borrowed var" {
            validateModule("""
                class A {}
                class C {
                    a: A = A()
                }
                fn test(borrow c: C) {
                    captureA(c.a)
                }
                fn captureA(a: A) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "simulateneous borrows of derived values" {
            validateModule("""
                class A {}
                class C {
                    mA: mut A = A()
                    cA: const A = A()
                }
                fn test() {
                    c: own C = C()
                    trigger(c.mA, c.cA)
                }
                fn trigger(borrow p1: mut A, borrow p2: const A) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "read capture doesn't end a lifetime" {
        validateModule("""
            class Test {
                m: S32 = 0
            }
            fn captureRead(p1: read Test) {}
            fn test() -> Test {
                v: own _ = Test()
                captureRead(v)
                return v
            }
        """.trimIndent())
            .shouldHaveNoDiagnostics()
    }

    "reassigning a variable resets the lifetime" - {
        "definitely with linear control flow" {
            validateModule("""
                class Test {}
                fn captureValue(p: mut Any) {}
                fn test() {
                    var v1: own _ = Test()
                    captureValue(v1)
                    set v1 = Test()
                    captureValue(v1)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "definitely with branched control flow" {
            validateModule("""
                class Test {}
                fn captureValue(p: mut Any) {}
                fn test(cond: Bool) {
                    var v1: own _ = Test()
                    captureValue(v1)
                    if cond {
                        set v1 = Test()
                    } else {
                        set v1 = Test()
                    }
                    captureValue(v1)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "maybe with branched control flow" {
            validateModule("""
                class Test {}
                fn captureValue(p: mut Any) {}
                fn test(cond: Bool) {
                    var v1: own _ = Test()
                    captureValue(v1)
                    if cond {
                        set v1 = Test()
                    }
                    captureValue(v1)
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic>()
        }
    }

    "borrowing X overriding" - {
        "overriding function cannot capture a parameter that's borrowed in the parent function" {
            validateModule("""
                interface I {
                    fn foo(self, borrow p: String)
                }
                class C : I {
                    override fn foo(self, capture p: String) {}
                } 
            """.trimIndent())
                .shouldFind<ExtendingOwnershipOverrideDiagnostic>()
        }

        "overriding function can borrow a parameter that's captured in the parent function" {
            validateModule("""
                interface I {
                    fn foo(self, capture p: String)
                }
                class C : I {
                    override fn foo(self, borrow p: String) {}
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "simultaneous borrows" - {
        "first read borrow, then mut borrow - OK" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: read C, borrow b: mut C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "first mut borrow, then read borrow - OK" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: mut C, borrow b: read C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "first mut borrow, then mut borrow - OK" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: mut C, borrow b: mut C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "first const borrow, then mut borrow - ERROR, the const borrow froze it" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: const C, borrow b: mut C) {}
            """.trimIndent())
                .shouldFind<FrozenVariableUsedAsMutableDiagnostic>()
        }

        "first mut borrow, then const borrow - ERROR" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: mut C, borrow b: const C) {}
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "first own, then mut borrow - ERROR" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: own C, borrow b: mut C) {}
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "first own, then const borrow - ERROR" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: own C, borrow b: const C) {}
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "first own, then read - OK" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger(borrow a: own C, borrow b: read C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "read mut read mut - OK" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c, c, c)
                }
                fn trigger(borrow a: read C, borrow b: mut C, borrow c: read C, borrow d: mut C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "start and complete a const borrow, then start and complete a mut borrow - the const borrow froze it" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    borrowConst(c)
                    borrowMut(c)
                }
                fn borrowMut(borrow p: mut C) {}
                fn borrowConst(borrow p: const C) {}
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "re-borrowing an own borrow incompatibly" {
            validateModule("""
                class C {}
                fn test(borrow p: own C) {
                    trigger(p, p)
                }
                fn trigger(borrow a: mut C, borrow b: const C) {}
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "triple borrow: read, mut, const" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c, c)
                }
                fn trigger(borrow a: read C, borrow b: mut C, borrow c: const C) {}
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "nested incompatible borrow" {
            validateModule("""
                class C {}
                intrinsic fn inner(borrow x: read C) -> S32
                fn trigger(borrow a: mut C, n: S32, borrow b: const C) {}
                fn test() {
                    c: own _ = C()
                    trigger(c, inner(c), c)
                }
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }

        "incompatible borrow using receiver" {
            validateModule("""
                class C {
                    intrinsic fn trigger(borrow self: mut _, borrow alias: const C)
                }
                fn test() {
                    c: own _ = C()
                    c.trigger(c)
                }
            """.trimIndent())
                .shouldFind<SimultaneousIncompatibleBorrowsDiagnostic>()
        }
    }

    "parameters typed by a type variable use the inferred mutability" - {
        "capture into a type variable ends the lifetime of an own argument" {
            validateModule("""
                class Test {}
                fn keep<A : read Test>(capture p: A) -> A = p
                fn test() {
                    a: own _ = Test()
                    s: own _ = keep(a)
                    t: own _ = a
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "a"
                }
        }

        "capture into a generic receiver ends the lifetime of an own argument" {
            validateModule("""
                class Test {
                    fn keep<A : read Test>(capture self: A) -> A = self
                }
                fn test() -> own Test {
                    a: own _ = Test()
                    s = a.keep()
                    return a
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "a"
                }
        }

        "borrow into a type variable borrows with the inferred mutability" {
            // an own value takes the mutability the bound of the type parameter asks for
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger<A : const C>(borrow a: A, borrow b: mut C) {}
            """.trimIndent())
                .shouldFind<FrozenVariableUsedAsMutableDiagnostic>()
        }

        "borrow into a type variable without a mutability in its bound borrows as mut" {
            validateModule("""
                class C {}
                fn test() {
                    c: own _ = C()
                    trigger(c, c)
                }
                fn trigger<A : read C>(borrow a: A, borrow b: mut C) {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "a capture in the object of a member access ends the lifetime" - {
        "reading a raw member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    t: Test = init
                }
                fn keep(p: mut Test) -> Holder = Holder(p)
                fn test() {
                    v: own Test = Test()
                    x = keep(v).t
                    y: own Test = v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "reading a virtual member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    export get fn n(self) -> S32 = 1
                }
                fn keep(p: mut Test) -> Holder = Holder()
                fn test() {
                    v: own Test = Test()
                    x = keep(v).n
                    y: own Test = v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "writing a raw member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    var n: S32 = 0
                }
                fn keep(p: mut Test) -> mut Holder = Holder()
                fn test() {
                    v: own Test = Test()
                    set keep(v).n = 3
                    y: own Test = v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "writing a virtual member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    private var n_: S32 = 0
                    export set fn n(self: mut _, v: S32) {
                        set self.n_ = v
                    }
                }
                fn keep(p: mut Test) -> mut Holder = Holder()
                fn test() {
                    v: own Test = Test()
                    set keep(v).n = 3
                    y: own Test = v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "in the object of a member assignment, then in the value" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    var n: S32 = 0
                }
                fn keep(p: mut Test) -> mut Holder = Holder()
                fn peek(borrow p: read Test) -> S32 = p.m
                fn test() {
                    v: own Test = Test()
                    set keep(v).n = peek(v)
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "in the value written to a virtual member" {
            validateModule("""
                class Test {
                    m: S32 = 0
                }
                class Holder {
                    private var n_: S32 = 0
                    export set fn n(self: mut _, v: S32) {
                        set self.n_ = v
                    }
                }
                fn keep(p: mut Test) -> S32 = 1
                fn test(h: mut Holder) {
                    v: own Test = Test()
                    set h.n = keep(v)
                    y: own Test = v
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }
    }
    "using an own value as const freezes it" - {
        val c = """
            class C {
                var m: S32 = 0
            }
        """.trimIndent()

        "it cannot be changed afterwards" {
            validateModule("""
                $c
                fn test() {
                    v: own C = C()
                    x: const C = v
                    set v.m = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "it can be used as const as often as needed" {
            validateModule("""
                $c
                fn test() -> const C {
                    v: own C = C()
                    x: const C = v
                    y: const C = v
                    return v
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "it cannot be used as mut in the same invocation" {
            validateModule("""
                $c
                fn trigger(borrow a: const C, borrow b: mut C) {}
                fn test() {
                    v: own C = C()
                    trigger(v, v)
                }
            """.trimIndent())
                .shouldFind<FrozenVariableUsedAsMutableDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "it may be frozen in a branch, which counts" {
            validateModule("""
                $c
                fn test(b: Bool) {
                    v: own C = C()
                    if b {
                        x: const C = v
                    }
                    set v.m = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "it cannot be frozen in a loop" {
            validateModule("""
                $c
                fn test(b: Bool) {
                    v: own C = C()
                    while b {
                        x: const C = v
                    }
                }
            """.trimIndent())
                .shouldFind<FreezingInLoopDiagnostic> {
                    it.variable.name.value shouldBe "v"
                }
        }

        "assigning a new value lifts it" {
            validateModule("""
                $c
                fn test() {
                    var v: own C = C()
                    x: const C = v
                    set v = C()
                    set v.m = 3
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
