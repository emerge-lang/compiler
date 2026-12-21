package compiler.compiler.negative

import compiler.diagnostic.NotIsolatedArgumentDiagnostic
import compiler.diagnostic.OwnDerivedValueCapturedDiagnostic
import compiler.diagnostic.OwnResultNeverIsolatedDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.ValueNotIsolatedDiagnostic
import compiler.diagnostic.VariableUsedAfterLifetimeDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class FreezingErrors : FreeSpec({
    val box = """
        class Box {
            var value: S32 = 0
        }
    """.trimIndent()

    "a constructed object is own only if everything it was constructed from is isolated" - {
        "a shared mut value makes it mut" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: const Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a hint names the value that is not isolated" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: const Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic> {
                    it.message shouldBe "This is neither const throughout nor an own value that is handed over, so the result of Container is mut, not own."
                }
        }

        "the hint traces back to where the value lost its isolation" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                class Wrap {
                    container: mut Container = init
                }
                fn test(shared: mut Box) {
                    inner: mut _ = Container(shared)
                    obj: const Wrap = Wrap(inner)
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic> {
                    it.becauseOf.map { hint -> hint.description } shouldBe listOf(
                        "inner holds that value",
                        "Container is given a value here that is not isolated, so its result is mut, not own",
                    )
                }
        }

        "no hint where the result needn't be own" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: mut Container = Container(shared)
                }
            """.trimIndent())
                .shouldNotFind<NotIsolatedArgumentDiagnostic>()
        }

        "a shared read value makes it mut" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn test(shared: read Box) {
                    obj: own Container = Container(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "it can still be used as mut" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test(shared: mut Box) {
                    obj: mut Container = Container(shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a new value keeps it own" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test() {
                    obj: const Container = Container(Box())
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a const value keeps it own" {
            validateModule("""
                $box
                class Container {
                    box: const Box = init
                }
                fn test(b: const Box) {
                    obj: own Container = Container(b)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an own variable keeps it own, and ends its lifetime" {
            validateModule("""
                $box
                class Container {
                    box: mut Box = init
                }
                fn test() {
                    b: own Box = Box()
                    obj: const Container = Container(b)
                    set b.value = 3
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "b"
                }
        }

        "an own variable captured as read ends its lifetime" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn test() {
                    b: own Box = Box()
                    obj: const Container = Container(b)
                    set b.value = 3
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "b"
                }
        }

        "an own variable captured as read stays alive if the object needn't be isolated" {
            validateModule("""
                $box
                class Container {
                    box: read Box = init
                }
                fn keep(c: read Box) {}
                fn test() {
                    b: own Box = Box()
                    keep(b)
                    set b.value = 3
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "applies in generic code" {
            validateModule("""
                class Holder<T> {
                    value: T = init
                }
                fn holderOf<T>(v: T) -> own Holder<T> = Holder(v)
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "applies to intrinsic functions" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = Array.new::<mut Box>(1, shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "intrinsic functions with const arguments still give own values" {
            validateModule("""
                fn test() {
                    arr: own Array<S32> = Array.new::<S32>(1, 0)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "a signature that can never give an own value is reported" - {
        val container = """
            class Container {
                box: mut Box = init
            }
        """.trimIndent()

        "a borrowed mut parameter can never be isolated" {
            validateModule("""
                $box
                $container
                intrinsic fn make(borrow b: mut Box) -> own Container
            """.trimIndent())
                .shouldFind<OwnResultNeverIsolatedDiagnostic>()
        }

        "a borrowed own parameter can never be isolated either" {
            validateModule("""
                $box
                $container
                intrinsic fn make(borrow b: own Box) -> own Container
            """.trimIndent())
                .shouldFind<OwnResultNeverIsolatedDiagnostic>()
        }

        "a captured parameter can take an own value" {
            validateModule("""
                $box
                $container
                intrinsic fn make(capture b: mut Box) -> own Container
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a borrowed read parameter can take a const value" {
            validateModule("""
                $box
                $container
                intrinsic fn make(borrow b: read Box) -> own Container
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a function with a body is not reported: its body is checked instead" {
            validateModule("""
                $box
                $container
                fn make(borrow b: mut Box) -> own Container {
                    set b.value = 1
                    return Container(Box())
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "an array literal is own only if its elements are isolated" - {
        "shared elements make it mut" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = [shared]
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a hint names the element that is not isolated" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: const Array<mut Box> = [Box(), shared]
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic>()
        }

        "shared elements are fine in a mut array" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    arr: mut Array<mut Box> = [shared]
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "new elements keep it own" {
            validateModule("""
                $box
                fn test() {
                    arr: const Array<mut Box> = [Box(), Box()]
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
    "only isolated values can be stored in an own object" - {
        val container = """
            $box
            class Container {
                var box: mut Box = init
                fn put(self: mut _, b: mut Box) {
                    set self.box = b
                }
                fn peek(self) -> S32 = self.box.value
            }
        """.trimIndent()

        "a shared value cannot be assigned to a member" {
            validateModule("""
                $container
                fn test(shared: mut Box) {
                    c: own Container = Container(Box())
                    set c.box = shared
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic> {
                    it.reason shouldBe ValueNotIsolatedDiagnostic.Reason.StoredInOwnObject
                }
        }

        "a new value can be assigned to a member" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = Container(Box())
                    set c.box = Box()
                    frozen: const Container = c
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an own value assigned to a member is handed over" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = Container(Box())
                    b: own Box = Box()
                    set c.box = b
                    set b.value = 3
                }
            """.trimIndent())
                .shouldFind<VariableUsedAfterLifetimeDiagnostic> {
                    it.variable.name.value shouldBe "b"
                }
        }

        "a shared value can be assigned to a member of a mut object" {
            validateModule("""
                $container
                fn test(c: mut Container, shared: mut Box) {
                    set c.box = shared
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a shared value cannot be passed to a function along with an own object it may change" {
            validateModule("""
                $container
                fn test(shared: mut Box) {
                    c: own Container = Container(Box())
                    c.put(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic> {
                    it.reason shouldBe ValueNotIsolatedDiagnostic.Reason.PassedAlongsideOwnObject("`c`")
                }
        }

        "a shared value can be passed alongside an own object if the function only borrows it" {
            validateModule("""
                $container
                fn add(borrow c: mut Container, borrow b: mut Box) {
                    set c.box.value = b.value
                }
                fn test(shared: mut Box) {
                    c: own Container = Container(Box())
                    add(c, shared)
                    frozen: const Container = c
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a new value can be passed to a function along with an own object it may change" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = Container(Box())
                    c.put(Box())
                    frozen: const Container = c
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a shared value can be passed to a function along with an own object it only reads" {
            validateModule("""
                $container
                fn compare(borrow c: read Container, other: mut Box) -> Bool = c.peek() == other.value
                fn test(shared: mut Box) {
                    c: own Container = Container(Box())
                    x = compare(c, shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "the own object itself can be passed again" {
            validateModule("""
                $container
                fn twice(borrow a: mut Container, borrow b: read Container) {}
                fn test() {
                    c: own Container = Container(Box())
                    twice(c, c)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
    "a value taken out of an own object can only be borrowed" - {
        val container = """
            $box
            class Inner {
                var box: mut Box = init
                fn put(self: mut _, b: mut Box) {
                    set self.box = b
                }
            }
            class Container {
                var box: mut Box = init
                var maybeBox: mut Box? = null
                inner: mut Inner = init
                boxes: mut Array<mut Box> = init
                fn leak(self: mut _) -> mut Box = self.box
            }
            fn newContainer() -> own Container = Container(Box(), Inner(Box()), [Box()])
        """.trimIndent()

        "it cannot be captured" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: mut Box = c.box
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic> {
                    it.ownObjectDescription shouldBe "`c`"
                }
        }

        "it can be captured as read" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: read Box = c.box
                    frozen: const Container = c
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "it can be borrowed" {
            validateModule("""
                $container
                fn change(borrow b: mut Box) {
                    set b.value = 3
                }
                fn test() {
                    c: own Container = newContainer()
                    set c.box.value = 2
                    change(c.box)
                    set c.inner.box.value = 4
                    frozen: const Container = c
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "it cannot be passed to a function that captures it" {
            validateModule("""
                $container
                fn keep(b: mut Box) {}
                fn test() {
                    c: own Container = newContainer()
                    keep(c.box)
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "it cannot be stored in another object" {
            validateModule("""
                $container
                fn test(other: mut Inner) {
                    c: own Container = newContainer()
                    set other.box = c.box
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "what a function gives back from it cannot be captured" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: mut Box = c.leak()
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "an element of an array in it cannot be captured" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: mut Box = c.boxes[0]
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "a value deeper down cannot be captured" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: mut Box = c.inner.box
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "it cannot be captured through !!" {
            validateModule("""
                $container
                fn test() {
                    c: own Container = newContainer()
                    alias: mut Box = c.maybeBox!!
                }
            """.trimIndent())
                .shouldFind<OwnDerivedValueCapturedDiagnostic>()
        }

        "it can be returned when the own object ends with the function" {
            validateModule("""
                $container
                fn test() -> mut Box {
                    c: own Container = newContainer()
                    return c.box
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a shared value cannot be stored deeper down" {
            validateModule("""
                $container
                fn test(shared: mut Box) {
                    c: own Container = newContainer()
                    set c.inner.box = shared
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic>()
        }

        "a shared value cannot be passed along with a value deeper down that may be changed" {
            validateModule("""
                $container
                fn test(shared: mut Box) {
                    c: own Container = newContainer()
                    c.inner.put(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic>()
        }
    }
    "nothing can be changed through a read reference" - {
        val holder = """
            $box
            class Holder<T> {
                var value: T = init
            }
            class Inner {
                var box: mut Box = init
                fn put(self: mut _, b: mut Box) {
                    set self.box = b
                }
            }
            class Container {
                boxes: mut Array<mut Box> = init
            }
        """.trimIndent()

        "what a member says concretely is read through it" {
            validateModule("""
                $holder
                fn test(r: read Container) -> mut Box = r.boxes[0]
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "capturing an own value as read keeps it own, nothing it owns can be changed through the reference" {
            validateModule("""
                $holder
                fn test() {
                    h: own Holder<mut Box> = Holder(Box())
                    r: read Holder<mut Box> = h
                    frozen: const Holder<mut Box> = h
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "capturing an own value as read keeps it own if nothing can be changed through the reference" {
            validateModule("""
                $holder
                fn test() {
                    h: own Holder<S32> = Holder(1)
                    r: read Holder<S32> = h
                    set h.value = 2
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "nothing owned can be changed through a read borrow" {
            validateModule("""
                $holder
                fn f(borrow a: read Holder<mut Inner>, b: mut Box) {
                    a.value.put(b)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }
    }

    "a destructor cannot change the object, it may be frozen" - {
        "of a class" {
            validateModule("""
                class C {
                    var x: S32 = 0
                    destructor {
                        set self.x = 1
                    }
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "of a token class, which is never frozen" {
            validateModule("""
                token class C {
                    var x: S32 = 0
                    destructor {
                        set self.x = 1
                    }
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
