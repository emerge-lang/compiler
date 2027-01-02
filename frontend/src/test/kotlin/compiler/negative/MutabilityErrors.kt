package compiler.compiler.negative

import compiler.diagnostic.ConstClassMemberNotConstDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class MutabilityErrors : FreeSpec({
    "class initialized in a val is immutable" - {
        "members cannot be mutated" {
            validateModule("""
                class X {
                    var a: S32 = init
                }
                fn test() {
                    myX = X(2)
                    set myX.a = 3
                }
            """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "cannot be assigned to a mut reference" {
            validateModule("""
                class X {
                    a: S32 = init
                }
                fn test() {
                    myX = X(2)
                    var otherX: mut X = myX
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.reason shouldBe "cannot assign a const value to a mut reference"
                }
        }

        "can be assigned to an const reference" {
            validateModule("""
                class X {
                    a: S32 = init
                }
                fn test() {
                    myX = X(2)
                    otherX: const X = myX
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "mutability from use-site generics" - {
        "prohibits writes to const element" {
            validateModule("""
                class A {
                    someVal: S32 = init
                }
                class B<T> {
                    var genericVal: T = init
                }
                fn test() {
                    myB: mut B<const A> = B::<const A>(A(3))
                    set myB.genericVal = A(2)
                    set myB.genericVal.someVal = 5
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.targetType.toString() shouldBe "mut testmodule.A"
                    it.sourceType.toString() shouldBe "const testmodule.A"
                }
        }
    }

    "a member of a type parameter type, through a reference of a mutability" - {
        val holder = """
            interface A {}
            class Holder<T> {
                var value: T = init
            }
        """.trimIndent()

        "through a read reference, is read" {
            validateModule(holder + "\n" + """
                fn f<T : mut A>(h: read Holder<T>) -> mut A {
                    return h.value
                }
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "through a read reference, is no T" {
            validateModule(holder + "\n" + """
                fn f<T : mut A>(h: read Holder<T>) -> T {
                    return h.value
                }
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "through a read reference, is a read T" {
            validateModule(holder + "\n" + """
                fn f<T : mut A>(h: read Holder<T>) -> read T {
                    return h.value
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "through a mut reference, is mut" {
            validateModule(holder + "\n" + """
                fn f<T : mut A>(h: mut Holder<T>) -> mut A {
                    return h.value
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "mutability errors when calling functions" - {
        "the type variables of the receiver are instantiated in the diagnostic" {
            validateModule("""
                import emerge.std.collections.Map

                fn test(map: const Map<String, S32>) {
                    set map["a"] = 1
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.targetType.toString() shouldBe "mut emerge.std.collections.Map<const String, const S32>"
                    it.sourceType.toString() shouldBe "const emerge.std.collections.Map<const String, const S32>"
                }
        }

        "mut value to const parameter" {
            validateModule("""
                class S {
                    field: S32
                }
                fn foo(p: const S) {}
                fn test(p: mut S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "A const value is needed here, this one is mut."
                }
        }

        "read value to mut parameter" {
            validateModule("""
                class S {
                    field: S32
                }
                fn foo(p: mut S) {}
                fn test(p: read S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "Cannot mutate this value, this is a read reference."
                }
        }

        "read value to const parameter" {
            validateModule("""
                class S {
                    field: S32
                }
                fn foo(p: const S) {}
                fn test(p: read S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "A const value is needed here. This is a read reference, immutability is not guaranteed."
                }
        }

        "const value to mut parameter" {
            validateModule("""
                class S {
                    field: S32
                }
                fn foo(p: mut S) {}
                fn test(p: const S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "Cannot mutate this value. In fact, this is an const value."
                }
        }

        "mut value to own parameter" {
            validateModule("""
                class S {
                    field: S32 = init
                }
                fn foo(p: own S) {}
                fn test(p: mut S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "An own value is needed here, this one is mut."
                }
        }

        "read value to own parameter" {
            validateModule("""
                class S {
                    field: S32 = init
                }
                fn foo(p: own S) {}
                fn test(p: read S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "An own value is needed here; this is a read reference."
                }
        }

        "const value to own parameter" {
            validateModule("""
                class S {
                    field: S32 = init
                }
                fn foo(p: own S) {}
                fn test(p: const S) {
                    foo(p)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.message shouldBe "An own value is needed here, this one is const."
                }
        }
    }

    "const classes" - {
        "a value of a const class fits a reference of any mutability" {
            validateModule("""
                class Foo : const Any {}
                fn test(s: S32, f: Foo) {
                    a: mut Any = s
                    b: own Any = s
                    c: read Any = s
                    d: const Any = s
                    e: mut Any = f
                    g: own Any = f
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "references to a const class are const whatever the mutability written" {
            validateModule("""
                class Foo : const Any {
                    var a: S32 = init
                }
                fn test(f: mut Foo) {
                    set f.a = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "objects of a const class can be constructed" {
            validateModule("""
                class Foo : const Any {
                    a: S32 = init
                }
                fn test() -> S32 {
                    f = Foo(2)
                    return f.a
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "constness carries over to subtypes" {
            validateModule("""
                interface Number : const Any {}
                class Foo : Number {
                    var a: S32 = init
                }
                fn test(f: mut Foo) {
                    set f.a = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a value of a subtype of a const interface fits a reference of any mutability" {
            validateModule("""
                interface Number : const Any {}
                class Foo : Number {}
                fn test(f: Foo) -> mut Number {
                    return f
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type variable of a given mutability takes a value of a const class" {
            validateModule("""
                fn foo<T>(p: mut T) {}
                fn bar<T>(p: own T) {}
                fn test(s: S32) {
                    foo(s)
                    bar(s)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "references to a type parameter bound to a const class fit each other whatever their mutability" {
            validateModule("""
                interface Number : const Any {}
                fn test<T : Number>(a: read T, b: mut T) {
                    x: own T = a
                    y: mut T = a
                    z: own Number = b
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type parameter bound to an intersection with a const component is const, its values fit own" {
            validateModule("""
                interface Number : const Any {}
                interface Foo {}
                fn test<T : Number & Foo>(a: read T) {
                    x: own T = a
                    y: own Foo = x
                    z: own Foo = a
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an intersection with a const component is const" {
            validateModule("""
                interface Number : const Any {}
                interface Foo {}
                fn test(a: Number & Foo) {
                    x: own Foo = a
                    y: own Number = a
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        listOf(
            "String" to "",
            "StackTraceElement" to "import emerge.core.unwind.StackTraceElement\n",
        ).forEach { (type, importStatement) ->
            "$type values from read and unmodified parameters are const" {
                validateModule(importStatement + """
                    fn acceptMut<T>(value: mut T) {}
                    fn acceptOwn<T>(value: own T) {}

                    fn readTargetFromRead(source: read $type) {
                        target: read $type = source
                    }
                    fn mutTargetFromRead(source: read $type) {
                        target: mut $type = source
                    }
                    fn constTargetFromRead(source: read $type) {
                        target: const $type = source
                    }
                    fn ownTargetFromRead(source: read $type) {
                        target: own $type = source
                    }
                    fn genericMutFromRead(source: read $type) {
                        acceptMut(source)
                    }
                    fn genericOwnFromRead(source: read $type) {
                        acceptOwn(source)
                    }

                    fn readTargetFromUnmodified(source: $type) {
                        target: read $type = source
                    }
                    fn mutTargetFromUnmodified(source: $type) {
                        target: mut $type = source
                    }
                    fn constTargetFromUnmodified(source: $type) {
                        target: const $type = source
                    }
                    fn ownTargetFromUnmodified(source: $type) {
                        target: own $type = source
                    }
                    fn genericMutFromUnmodified(source: $type) {
                        acceptMut(source)
                    }
                    fn genericOwnFromUnmodified(source: $type) {
                        acceptOwn(source)
                    }
                """.trimIndent()) should haveNoDiagnostics()
            }

            "$type fields read through a read holder are const" {
                validateModule(importStatement + """
                    class Holder<T> {
                        value: T = init
                    }
                    fn acceptMut<T>(value: mut T) {}
                    fn acceptOwn<T>(value: own T) {}

                    fn readTarget(holder: read Holder<$type>) {
                        target: read $type = holder.value
                    }
                    fn mutTarget(holder: read Holder<$type>) {
                        target: mut $type = holder.value
                    }
                    fn constTarget(holder: read Holder<$type>) {
                        target: const $type = holder.value
                    }
                    fn ownTarget(holder: read Holder<$type>) {
                        target: own $type = holder.value
                    }
                    fn genericMut(holder: read Holder<$type>) {
                        acceptMut(holder.value)
                    }
                    fn genericOwn(holder: read Holder<$type>) {
                        acceptOwn(holder.value)
                    }
                """.trimIndent()) should haveNoDiagnostics()
            }
        }

        "members must be const" - {
            "a member of a read type is rejected" {
                validateModule("""
                    class Box {
                        var value: S32 = 0
                    }
                    class Container : const Any {
                        box: Box = init
                    }
                """.trimIndent())
                    .shouldFind<ConstClassMemberNotConstDiagnostic> {
                        it.memberVariable.name.value shouldBe "box"
                    }
            }

            "a member of a mut type is rejected" {
                validateModule("""
                    class Box {
                        var value: S32 = 0
                    }
                    class Container : const Any {
                        box: mut Box = init
                    }
                """.trimIndent())
                    .shouldFind<ConstClassMemberNotConstDiagnostic>()
            }

            "a member with a type argument that is not const is rejected" {
                validateModule("""
                    class Box {
                        var value: S32 = 0
                    }
                    class Container : const Any {
                        boxes: const Array<read Box> = init
                    }
                """.trimIndent())
                    .shouldFind<ConstClassMemberNotConstDiagnostic>()
            }

            "a member typed with a type parameter whose bound is not const is rejected" {
                validateModule("""
                    class Container<T> : const Any {
                        value: T = init
                    }
                """.trimIndent())
                    .shouldFind<ConstClassMemberNotConstDiagnostic>()
            }

            "members that are const throughout are fine" {
                validateModule("""
                    class Box {
                        var value: S32 = 0
                    }
                    interface Number : const Any {}
                    class Container<T : const Any> : const Any {
                        a: const Box = init
                        b: const Array<const Box> = init
                        c: String = init
                        d: Number? = init
                        e: T = init
                        f: Box = Box()
                        var g: S32 = 0
                    }
                """.trimIndent()) should haveNoDiagnostics()
            }
        }
    }

    "a type parameter that is mentioned in its own bound" - {
        "is const if the bound is" {
            validateModule("""
                interface Ordered<T> {}
                interface Holder<T> {
                    get fn held(self) -> T
                }
                fn test<T : const Ordered<T>>(holder: read Holder<T>) -> T = holder.held
            """.trimIndent()) should haveNoDiagnostics()
        }

        "is not const if the bound is not" {
            validateModule("""
                interface Ordered<T> {}
                interface Holder<T> {
                    get fn held(self) -> T
                }
                fn test<T : Ordered<T>>(holder: read Holder<T>) -> T = holder.held
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "is not const throughout if the bound mentions a mut one" {
            validateModule("""
                interface Ordered<T> {}
                interface Holder<T> {
                    get fn held(self) -> T
                }
                fn test<T : const Ordered<mut T>>(holder: read Holder<T>) -> T = holder.held
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }
    }
})
