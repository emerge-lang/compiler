package compiler.compiler.negative

import compiler.binding.type.GenericTypeReference
import compiler.binding.type.RootResolvedTypeReference
import compiler.diagnostic.AmbiguousTypeReferenceDiagnostic
import compiler.diagnostic.CyclicSubtypeCheckDiagnostic
import compiler.diagnostic.Diagnostic
import compiler.diagnostic.IllegalIntersectionTypeDiagnostic
import compiler.diagnostic.MissingTypeArgumentDiagnostic
import compiler.diagnostic.ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.SimplifiableIntersectionTypeDiagnostic
import compiler.diagnostic.SuperfluousTypeArgumentsDiagnostic
import compiler.diagnostic.TypeArgumentOutOfBoundsDiagnostic
import compiler.diagnostic.TypeParameterBoundedByItselfDiagnostic
import compiler.diagnostic.TypeVariableNotInferableDiagnostic
import compiler.diagnostic.UnknownTypeDiagnostic
import compiler.diagnostic.UnsatisfiableTypeVariableConstraintsDiagnostic
import compiler.diagnostic.UnsupportedTypeUsageVarianceDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.WildcardTypeArgumentWithVarianceDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import io.kotest.matchers.shouldNotBe
import io.kotest.matchers.types.shouldBeInstanceOf

class TypeErrors : FreeSpec({
    "generics" - {
        "assign to out-variant type parameter" {
            validateModule("""
                interface A {}
                class B : A {}
                class X<T> {
                    var prop: T = init
                }
                
                fn foo(myX: mut X<out A>) {
                    set myX.prop = B()
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "assignment of generically typed value to directly typed variable" {
            validateModule("""
                fn foo<T>(p: T) {
                    x: Any? = p
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "assignment of directly typed value to generically typed variable" {
            validateModule("""
                fn foo<T>() {
                    x: T = false
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.simpleName shouldBe "Bool"
                    it.targetType.shouldBeInstanceOf<GenericTypeReference>().simpleName shouldBe "T"
                }
        }

        "assignment to generically typed member variable" - {
            "matching types should pass" {
                validateModule("""
                    class Foo<T> {
                        var prop: T = init
                    }
                    fn test<T>(tInst1: T, tInst2: T) {
                        var v = Foo(tInst1)
                        set v.prop = tInst2
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "mismatch should error" {
                validateModule("""
                    class Foo<T> {
                        var x: T = init
                    }
                    fn test<T>(tInst1: T) {
                        var v = Foo(tInst1)
                        set v.x = false
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const Bool"
                        it.targetType.toString() shouldBe "T"
                    }
            }
        }

        "reference to generic type with arguments out of bounds" - {
            "unspecified variance" {
                validateModule("""
                    interface I {}
                    class X<T : I> {}
                    
                    x: X<Any>
                """.trimIndent())
                        .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }

            "out variance" {
                validateModule("""
                    interface I {}
                    class X<out T : I> {}
                    
                    x: X<Any>
                """.trimIndent())
                        .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }

            "in variance" {
                validateModule("""
                    interface I {}
                    class X<in T : I> {}
                    
                    fn test(p: X<Any>) {}
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }
        }

        "reference to generic type with no type arguments when they are required" {
            validateModule("""
                class X<T> {}
                fn test(p: X) {}
            """.trimIndent())
                .shouldFind<MissingTypeArgumentDiagnostic> {
                    it.parameter.name.value shouldBe "T"
                }
        }

        "reference to generic type with too many type arguments when they are required" {
            validateModule("""
                class X<T> {}
                fn test(p: X<S32, S32, Bool>) {}
            """.trimIndent())
                .shouldFind<SuperfluousTypeArgumentsDiagnostic> {
                    it.nExpected shouldBe 1
                    it.firstSuperfluousArgument.toString() shouldBe "S32"
                }
        }

        "reference to generic type with mismatching parameter variance".config(enabled = false) {
            // re-enable when declaration-site variance is implemented
            validateModule("""
                class X<in T> {}
                fn test(p: X<out Any>) {}
            """.trimIndent())
                .shouldFind<Diagnostic> { null shouldBe "diagnostic type not present "}

            validateModule("""
                class X<out T> {}
                fn test(p: X<in Any>) {}
            """.trimIndent())
                .shouldFind<Diagnostic> { null shouldBe "diagnostic type not present "}
        }

        "reference to generic type with superfluous parameter variance".config(enabled = false) {
            // re-enable when declaration-site variance is implemented
            validateModule("""
                class X<in T> {}
                fn test(p: X<in Any>) {}
            """.trimIndent())
                .shouldFind<Diagnostic> { null shouldBe "diagnostic type not present "}
        }

        "reference to generic type with incompatible type argument mutability" - {
            "declaration-site" {
                validateModule("""
                    class A<T : mut Any> {
                        prop: T
                    }
                    class B {}
                    fn foo(p: A<const B>) {}
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic> {
                        it.argument.toString() shouldBe "const testmodule.B"
                    }
            }

            "use-site" {
                validateModule("""
                    class A<T : mut Any> {
                        prop: T = init
                    }
                    class B {}
                    fn test(b: const B) {
                        x = A(b)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const testmodule.B"
                        it.targetType.toString() shouldBe "mut Any"
                        it.reason shouldBe "cannot assign a const value to a mut reference"
                    }
            }

            "a const class fits any mutability" {
                validateModule("""
                    class A<T : mut Any> {
                        prop: T = init
                    }
                    fn foo(p: A<S32>) {}
                    x = A(2)
                """.trimIndent()) should haveNoDiagnostics()
            }
        }

        "Nothing to a type parameter" - {
            "of a fitting mutability" {
                validateModule("""
                    interface A {}
                    fn f<T : mut A>(n: own Nothing) -> T {
                        return n
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "of any other mutability, as Nothing is const" {
                validateModule("""
                    interface A {}
                    fn f<T : mut A>(n: read Nothing) -> T {
                        return n
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "a type parameter bounded by Nothing to another type parameter" - {
            "of a fitting mutability" {
                validateModule("""
                    interface A {}
                    fn f<N : Nothing, T : A>(n: N) -> T {
                        return n
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "of any other mutability, as Nothing is const" {
                validateModule("""
                    interface A {}
                    fn f<N : read Nothing, T : mut A>(n: N) -> T {
                        return n
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "a type parameter to a nullable intersection that includes it" {
            validateModule("""
                interface A {}
                fn f<T : A?>(t: T) -> A? & T {
                    return t
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics(setOf(Diagnostic.Severity.CONSECUTIVE, Diagnostic.Severity.WARNING))
        }

        "an intersection with a type parameter, instantiated" - {
            val holder = """
                interface A {}
                interface B {}
                interface E {}
                class Holder<T> {
                    var value: A & T = init
                }
            """.trimIndent()

            "in the class itself" {
                validateModule(holder)
                    .shouldHaveNoDiagnostics()
            }

            "with a nullable type, is non-nullable" {
                validateModule(holder + "\n" + """
                    fn f(h: Holder<E?>) -> A & E {
                        return h.value
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "with an intersection" {
                validateModule(holder + "\n" + """
                    fn f(h: Holder<B & E>) -> A & B & E {
                        return h.value
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "an argument to an intersection with a type parameter bound already, another component covering it" - {
            val types = """
                interface A {}
                interface E {}
                fn f<T>(p: E & T) {}
                class D<T> {
                    u: E & T = init
                    fn m(self, p: E & T) {}
                }
            """.trimIndent()

            "is taken" {
                validateModule(types + "\n" + """
                    fn test(x: E & A, d: D<A>) {
                        f::<A>(x)
                        f(x)
                        d.m(d.u)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "of the wrong type parameter, isn't" {
                validateModule(types + "\n" + """
                    fn test(x: E) {
                        f::<A>(x)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }
        }

        "a bound that mentions an earlier type parameter" - {
            val types = """
                interface A {}
                class B : A {}
                class C {}
                fn f<U, T : U>(t: T) -> U {
                    return t
                }
                class Twin<U, T : U> {}
            """.trimIndent()

            "takes type arguments within the instantiated bound" {
                validateModule(types + "\n" + """
                    fn g(b: B) -> A {
                        return f::<A, B>(b)
                    }
                    fn h(x: Twin<A, B>) {}
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "of a function, doesn't take a type argument outside the instantiated bound" {
                validateModule(types + "\n" + """
                    fn g(c: C) {
                        f::<A, C>(c)
                    }
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }

            "of a class, doesn't take a type argument outside the instantiated bound" {
                validateModule(types + "\n" + """
                    fn h(x: Twin<A, C>) {}
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }

            "a member of the one, instantiated, is a value of the other" {
                validateModule(types + "\n" + """
                    class Holder<U, T : U> {
                        t: T = init
                        fn take(self, u: U) {}
                    }
                    fn h(x: Holder<A, B>) {
                        x.take(x.t)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "a type parameter to another type parameter, by its bound" - {
            "an intersection of the other type parameter" {
                validateModule("""
                    interface A {}
                    interface B {}
                    fn f<P : A, T : P & B>(t: T) -> P {
                        return t
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "an intersection that has no values is Nothing" {
                validateModule("""
                    interface A {}
                    class F : A {}
                    class G : A {}
                    fn f<T : F & G, U : A>(t: T) -> U {
                        return t
                    }
                """.trimIndent())
                    .shouldFind<SimplifiableIntersectionTypeDiagnostic>()
                    .shouldNotFind<ReturnTypeMismatchDiagnostic>()
            }
        }

        "non-nullable reference to a type parameter" - {
            "takes the possibly null type parameter it narrows" {
                validateModule("""
                    fn f<V : Any?>(p: V!) {
                        x: V = p
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "is non-nullable" {
                validateModule("""
                    fn f<V : Any?>(p: V!) -> Any {
                        return p
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "is non-nullable, also bounded by a nullable type parameter" {
                validateModule("""
                    fn f<U : Any?, V : U?>(p: V!) -> Any {
                        return p
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "doesn't take the possibly null type parameter" {
                validateModule("""
                    fn f<V : Any?>(p: V) {
                        x: V! = p
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "as a parameter, doesn't take a possibly null type parameter" {
                validateModule("""
                    fn f<T : Any?>(p: T!) -> Any {
                        return p
                    }
                    fn g<U : Any?>(u: U) -> Any {
                        return f(u)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "as a parameter, takes a non-null type parameter" {
                validateModule("""
                    fn f<T : Any?>(p: T!) -> Any {
                        return p
                    }
                    fn g<U : Any>(u: U) -> Any {
                        return f(u)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "doesn't take a possibly null type parameter bounded by it" {
                validateModule("""
                    fn f<V : Any?, W : V>(p: W) {
                        x: V! = p
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "instantiated with a nullable type, is non-nullable" {
                validateModule("""
                    class Holder<V : Any?> {
                        var value: V! = init
                    }
                    fn f(h: Holder<S32?>) -> S32 {
                        return h.value
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "instantiated with a nullable type, is the nullable type where it is nullable" {
                validateModule("""
                    class Holder<V : Any?> {
                        var value: V = init
                    }
                    fn f(h: Holder<S32?>) -> S32 {
                        return h.value
                    }
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }

            "in the return type of an invocation, is non-nullable" {
                validateModule("""
                    fn f<T : Any?>(t: T, n: T!) -> T! {
                        return n
                    }
                    fn g(a: S32?) -> S32 {
                        return f(a, 1)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "in a type argument of the return type of an invocation, is non-nullable" {
                validateModule("""
                    class Box<E> {
                        var v: E = init
                    }
                    fn f<T : Any?>(t: T, n: T!) -> Box<T!> {
                        return Box(n)
                    }
                    fn g(a: S32?) {
                        b: Box<S32?> = f(a, 1)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }
        }

        "a type parameter with a mutability" - {
            "takes values of a fitting mutability only, with the type argument given" {
                validateModule("""
                    interface A {
                        fn mutate(self: mut _)
                    }
                    interface B : A {}
                    fn g<X : read A>(p: mut X) {
                        p.mutate()
                    }
                    fn f(b: const B) {
                        g::<const B>(b)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const testmodule.B"
                    }
            }

            "takes values of a fitting mutability only, with the type argument inferred" {
                validateModule("""
                    interface A {
                        fn mutate(self: mut _)
                    }
                    fn g<X : read A>(p: mut X) {
                        p.mutate()
                    }
                    fn f<T : read A>(t: const T) {
                        g(t)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const T"
                    }
            }

            "takes values of a fitting mutability" {
                validateModule("""
                    interface A {
                        fn mutate(self: mut _)
                    }
                    interface B : A {}
                    fn g<X : read A>(p: mut X) {
                        p.mutate()
                    }
                    fn f(b: mut B) {
                        g::<mut B>(b)
                        g(b)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "has the mutability it is given after the fact" {
                validateModule("""
                    interface A {}
                    fn f<T : read A>(p: const T) {
                        x: read _ = p
                        y: const T = x
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "read T"
                        it.targetType.toString() shouldBe "const T"
                    }
            }

            "is instantiated to its type argument of the mutabilities of both" {
                validateModule("""
                    interface A {}
                    interface B : A {}
                    class Box<X : read A> {
                        p: mut X = init
                    }
                    fn f(b: mut Box<read B>) -> mut B {
                        return b.p
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "in a type argument of the return type of an invocation, is of that mutability" {
                validateModule("""
                    class Box<E> {
                        var v: E = init
                    }
                    class Foo {}
                    fn f<T : Any>(t: T, m: mut T) -> Box<mut T> {
                        return Box(m)
                    }
                    fn g(a: read Foo, m: mut Foo) {
                        b: Box<read Foo> = f(a, m)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "in a type argument of the return type of an invocation, takes values of that mutability" {
                validateModule("""
                    class Box<E> {
                        var v: E = init
                    }
                    class Foo {}
                    fn f<T : Any>(t: T, m: mut T) -> Box<mut T> {
                        return Box(m)
                    }
                    fn g(a: read Foo, m: mut Foo) {
                        b: Box<mut Foo> = f(a, m)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "values of different types that each are a type argument to a supertype of their own" {
            // the closest common supertype of A and B is Equatable<out _the closest common supertype of A and B_>
            validateModule("""
                class A : Equatable<A> {
                    override operator fn equals(self, borrow other: read A) -> Bool = true
                }
                class B : Equatable<B> {
                    override operator fn equals(self, borrow other: read B) -> Bool = true
                }
                class Two<T> {
                    first: T = init
                    second: T = init
                }
                fn test() -> read Equatable<*> {
                    two = Two(A(), B())
                    return two.first
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "generic validation involving multiple values of different types" {
            /*
            ideally, the compiler should argue this way:
            1. expected return type of invoking the A-constructor is A<S32>,
               hence T = S32 (unnegotiable)
            2. the numeric literal 2 conforms to S32 -> all good
            3. the boolean literal false doesn't conform to S32 -> report an error

            But it currently doesn't. This is tricky to integrate into the type unification process,
            and I've given up last time I tried. So, the compiler currently reasons like so:

            1. expected return type of invoking the A-constructor is A<S32>,
               hence T = S32 (negotiable)
            2. the numeric literal 2 conforms to S32 -> all good
            3. the boolean literal false doesn't conform to S32
               but the type of the literal conforms to the bound of T (which is read Any?),
               so rebind T to the closest common supertype of Bool and S32, which is NonToken;
               hence now T = NonToken
            4. The return type of the constructor invocation is (correctly!!) determined to be A<NonToken>
            5. the return value of the constructor doesn't conform to the expected A<S32> -> report an error ("NonToken is not a subtype of S32")
             */

            validateModule("""
                class A<T> {
                    propOne: T = init
                    propTwo: T = init
                }
                x: A<S32> = A(2, false)
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "const Autocopy & Equatable<out read Any?> & emerge.core.hash.Hashable & Printable"
                    it.targetType.toString() shouldBe "const S32"
                }
        }

        "use-site variance errors" - {
            "in type at class member".config(enabled = false) {
                // re-enable when declaration-site variance is implemented
                validateModule("""
                    class X<in T> {
                        prop: T = init
                    }
                """.trimIndent())
                    .shouldFind<UnsupportedTypeUsageVarianceDiagnostic>()
            }
        }

        "nullability modification on type parameter" - {
            "to nullable" {
                validateModule("""
                    class Test<T : Any> {
                        x: T = init
                        fn getX<^m>(self: ^m _) -> ^m T? = self.x
                    }
                    fn test() {
                        y: String? = Test("abc").getX()
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "parameter typed as a type parameter without explicit nullability takes nullabilit of its use-site bound" {
                validateModule("""
                    intrinsic fn foo<T : Any?>(p: T) -> S32
                    fn test() {
                        foo::<String?>(null)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "type arguments for a type that doesn't define parameters" {
            validateModule("""
                class C {}
                fn test(p: C<S32, S32>) {}
            """.trimIndent())
                .shouldFind<SuperfluousTypeArgumentsDiagnostic>()
        }

        "unsatisfiable compound constraints" - {
            "failing on supertype constraint" {
                validateModule("""
                    class A {}
                    class B {}
                    interface X<T> {}
                    
                    fn foo<E, F : X<E>>(p1: F, p2: F) {}
                    
                    fn trigger<P1 : X<A>, P2: X<B>>(p1: P1, p2: P2) {
                        foo(p1, p2)
                    }
                """.trimIndent())
                    .shouldFind<UnsatisfiableTypeVariableConstraintsDiagnostic> {
                        it.parameter.name.value shouldBe "E"
                    }
            }

            "failing on subtype constraint, lower bound not satisfiable" {
                validateModule("""
                    class A {}
                    class B {}
                    interface X<T> {}                    
                   
                    fn foo<E>(p1: X<in E>, p2: X<in E>) {}
                    
                    fn trigger(p1: X<A>, p2: X<B>) {
                        foo(p1, p2)
                    }
                """.trimIndent())
                    .shouldFind<UnsatisfiableTypeVariableConstraintsDiagnostic> {
                        it.parameter.name.value shouldBe "E"
                    }
            }

            "failing on subtype constraint, upper bounds incompatible with lower bound" {
                validateModule("""
                    class A {}
                    class B {}
                    
                    interface X<T> {}
                    
                    fn foo<E>(p0: X<out E>, p1: X<in E>) {}
                    
                    fn trigger(p0: X<A>, p1: X<B>) {
                        foo(p0, p1)
                    }
                """.trimIndent())
                    .shouldFind<UnsatisfiableTypeVariableConstraintsDiagnostic> {
                        it.parameter.name.value shouldBe "E"
                    }
            }

            "failing on exact constraint, not compatible with default upper bound" {
                validateModule("""
                    class A {}
                    class B {}
                    interface X<T : A> {}
                    
                    fn trigger(p: X<B>) {}
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }
        }

        "wildcard type argument" - {
            "is the bound of the parameter" {
                validateModule("""
                    interface Animal {}
                    class Box<T : Animal> {
                        v: T = init
                    }
                    fn test(b: Box<*>) -> Animal = b.v
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "is the bound as the other type arguments make it" - {
                val declarations = """
                    interface Ordering<T> {}
                    class StringOrdering : Ordering<String> {}
                    class NumberOrdering : Ordering<S32> {}
                    class Sorted<T, C : Ordering<T>> {
                        c: C = init
                    }
                """.trimIndent()

                "takes a value that fits" {
                    validateModule(declarations + "\n" + """
                        fn test(s: Sorted<String, StringOrdering>) -> Sorted<String, *> = s
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "reads as the instantiated bound" {
                    validateModule(declarations + "\n" + """
                        fn test(s: Sorted<String, *>) -> Ordering<String> = s.c
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "doesn't read as the bound for another type argument" {
                    validateModule(declarations + "\n" + """
                        fn test(s: Sorted<String, *>) -> Ordering<S32> = s.c
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }

                "with a wildcard for the other type argument, too" {
                    validateModule(declarations + "\n" + """
                        fn test(s: Sorted<S32, NumberOrdering>) -> Ordering<*> {
                            any: Sorted<*, *> = s
                            return any.c
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }
            }

            "of a parameter that is bounded by itself" {
                validateModule("""
                    interface Ordered<T> {}
                    class Max<T : Ordered<T>> {
                        v: T = init
                    }
                    class Version : Ordered<Version> {}
                    fn test(m: Max<Version>) -> Ordered<*> {
                        any: Max<*> = m
                        return any.v
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "wildcard type argument with variance" - {
            "in" {
                validateModule("""
                    interface I<T> {}
                    fn trigger(p: I<in *>) {}
                """.trimIndent())
                    .shouldFind<WildcardTypeArgumentWithVarianceDiagnostic>()
            }

            "out" {
                validateModule("""
                    interface I<T> {}
                    fn trigger(p: I<out *>) {}
                """.trimIndent())
                    .shouldFind<WildcardTypeArgumentWithVarianceDiagnostic>()
            }
        }
    }

    "array literal" - {
        "with no elements is Array<Any>" {
            validateModule("""
                x = []
                y: Array<String> = x
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "read Any"
                    it.targetType.toString() shouldBe "const String"
                }
        }

        "infers array type from elements" - {
            "all the same" {
                validateModule("""
                    x = [1, 2, 3]
                    y: Array<String> = x
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const S32"
                        it.targetType.toString() shouldBe "const String"
                    }
            }

            "different types" {
                validateModule("""
                    x = [1, 2, 4, 5]
                    y: Array<String> = x
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "const S32"
                        it.targetType.toString() shouldBe "const String"
                    }
            }
        }

        "uses element type from expected return" {
            validateModule("""
                x: Array<S32> = [1, 2, 3, 4]
                y: Array<String> = x
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "const S32"
                    it.targetType.toString() shouldBe "const String"
                }
        }

        "validates expected return element type against elements" {
            validateModule("""
                x: Array<S32> = [1, 2, 3, "4"]
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "const String"
                    it.targetType.toString() shouldBe "const S32"
                }
        }
    }

    "intersection types" - {
        "superfluous components" {
            validateModule("""
                interface I {}
                interface S : I {}
                
                fn trigger(p: I & S) {}
            """.trimIndent())
                .shouldFind<SimplifiableIntersectionTypeDiagnostic> {
                    it.complicatedType.toString() shouldBe "I & S"
                    it.simplerVersion.toString() shouldBe "read testmodule.S"
                }

            validateModule("""
                fn trigger(p: S32 & read Any) {}
            """.trimIndent())
                .shouldFind<SimplifiableIntersectionTypeDiagnostic> {
                    it.complicatedType.toString() shouldBe "S32 & read Any"
                    it.simplerVersion.toString() shouldBe "const S32"
                }

            validateModule("""
                fn trigger(p: read Any & S32) {}
            """.trimIndent())
                .shouldFind<SimplifiableIntersectionTypeDiagnostic> {
                    it.complicatedType.toString() shouldBe "read Any & S32"
                    it.simplerVersion.toString() shouldBe "const S32"
                }

            validateModule("""
                interface I {}
                
                fn trigger(p: read I & mut Any) {}
            """.trimIndent())
                .shouldFind< SimplifiableIntersectionTypeDiagnostic> {
                    it.complicatedType.toString() shouldBe "read I & mut Any"
                    it.simplerVersion.toString() shouldBe "mut testmodule.I"
                }
        }

        "erroneous components" - {
            "directly erroneous" {
                validateModule("""
                    fn trigger(p: Missing & read Any) {}
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SimplifiableIntersectionTypeDiagnostic>()
            }

            "erroneous type argument" {
                validateModule("""
                    class Box<T> {}
                    fn trigger(p: Box<Missing> & read Any) {}
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SimplifiableIntersectionTypeDiagnostic>()
            }

            "erroneous generic bound" {
                validateModule("""
                    fn trigger<T : Missing>(p: T & read Any) {}
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SimplifiableIntersectionTypeDiagnostic>()
            }
        }

        "valid generic bound control" {
            validateModule("""
                fn trigger<T : Any>(p: T & read Any) {}
            """.trimIndent())
                .shouldFind<SimplifiableIntersectionTypeDiagnostic>()
        }

        "conflicting components - same base type twice with different params" {
            validateModule("""
                interface X<T> {}
                
                fn trigger(p: X<Any> & X<S32>) {}
            """.trimIndent())
                .shouldFind<IllegalIntersectionTypeDiagnostic>()
        }

        "diamond inheritance with with parametric root type, given different type arguments" - {
            "in supertype list" - {
                "one is a subtype of the other" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        interface D : B<S32, UWord> & C<Any, UWord> {}
                    """.trimIndent())
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.ERROR
                            it.diamondRoot.canonicalName.toString() shouldBe "testmodule.A"
                            it.parameter.name.value shouldBe "TA"
                        }
                }

                "disjoint types" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        interface D : B<S32, UWord> & C<S64, UWord> {}
                    """.trimIndent())
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.ERROR
                            it.diamondRoot.canonicalName.toString() shouldBe "testmodule.A"
                            it.parameter.name.value shouldBe "TA"
                        }
                }

                "one is unresolved" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        interface D : B<S32, UWord> & C<S32, ThisTypeDoesntExist> {}
                    """.trimIndent())
                        .shouldFind<UnknownTypeDiagnostic> {
                            it.erroneousReference.simpleName shouldBe "ThisTypeDoesntExist"
                        }
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.CONSECUTIVE
                        }
                }
            }

            "in intersection type" - {
                "one is a subtype of the other" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        fn trigger(p: B<S32, UWord> & C<Any, UWord>) {}
                    """.trimIndent())
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.ERROR
                            it.diamondRoot.canonicalName.toString() shouldBe "testmodule.A"
                            it.parameter.name.value shouldBe "TA"
                        }
                }

                "disjoint types" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        fn trigger(p: B<S32, UWord> & C<S64, UWord>) {}
                    """.trimIndent())
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.ERROR
                            it.diamondRoot.canonicalName.toString() shouldBe "testmodule.A"
                            it.parameter.name.value shouldBe "TA"
                        }
                }

                "one is unresolved" {
                    validateModule("""
                        interface A<TA, XA> {}
                        interface B<TB, XB> : A<TB, XB> {}
                        interface C<TC, XC> : A<TC, XC> {}
                        fn trigger(p: B<S32, UWord> & C<S32, ThisTypeDoesntExist>) {}
                    """.trimIndent())
                        .shouldFind< UnknownTypeDiagnostic> {
                            it.erroneousReference.simpleName shouldBe "ThisTypeDoesntExist"
                        }
                        .shouldFind<ParametricDiamondInheritanceWithDifferentTypeArgumentsDiagnostic> {
                            it.severity shouldBe Diagnostic.Severity.CONSECUTIVE
                        }
                }
            }
        }
    }

    "bound that mentions the type parameter and cannot be resolved" - {
        "unknown type" {
            validateModule("""
                class Max<T : Unknown<T>> {}
                fn test(m: Max<*>) {
                    any: Max<*> = m
                }
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic> {
                    it.erroneousReference.simpleName shouldBe "Unknown"
                }
        }

        "unknown type, with the type parameter inferred" {
            validateModule("""
                class Max<T : Unknown<T>> {
                    value: T = init
                }
                fn max<T : Unknown<T>>(a: T, b: T) -> T = a
                fn test() {
                    m = Max(3 as S32)
                    n = max(3 as S32, 4 as S32)
                }
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic>(allowMultiple = true) {
                    it.erroneousReference.simpleName shouldBe "Unknown"
                }
        }

        "unknown types that mention each others parameter" {
            validateModule("""
                class Both<A : Unknown<A>, B : Unknown<A, B>> {}
                fn test(m: Both<*, *>) {
                    any: Both<*, *> = m
                }
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic>(allowMultiple = true)
        }

        "ambiguous type" {
            validateModule("""
                interface Comparable<T> {}
                class Max<T : Comparable<T>> {}
                fn test(m: Max<*>) {
                    any: Max<*> = m
                }
            """.trimIndent())
                .shouldFind<AmbiguousTypeReferenceDiagnostic>()
        }
    }

    "F-bounds" - {
        val ord = """
            interface Ord<T> {
                fn compare(self, other: T) -> S32
            }
            class Num : Ord<Num> {
                override fn compare(self, other: Num) -> S32 {
                    return 0
                }
            }
            class Bad {}
        """.trimIndent()

        "a type parameter bounded in terms of itself is inferred" {
            validateModule(ord + "\n" + """
                fn max<T : Ord<in T>>(a: T, b: T) -> T {
                    return a
                }
                fn test(p: read Num) {
                    x: Num = max(Num(), Num())
                    y: read Num = max(p, Num())
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "an F-bound invariant in its parameter takes the mutability of the supertype literally" - {
            "read arguments are accepted" {
                validateModule(ord + "\n" + """
                    fn max<T : Ord<T>>(a: T, b: T) -> T {
                        return a
                    }
                    fn test(p: read Num) {
                        x: read Num = max(p, p)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "own arguments are rejected" {
                validateModule(ord + "\n" + """
                    fn max<T : Ord<T>>(a: T) -> T {
                        return a
                    }
                    fn test() {
                        max(Num())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }
        }

        "an argument outside the F-bound is rejected" {
            validateModule(ord + "\n" + """
                fn max<T : Ord<in T>>(a: T) -> T {
                    return a
                }
                fn test() {
                    max(Bad())
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "an F-bounded variable without a lower bound cannot be inferred" {
            validateModule(ord + "\n" + """
                intrinsic fn make<T : Ord<T>>() -> T
                fn test() {
                    make()
                }
            """.trimIndent())
                .shouldFind<TypeVariableNotInferableDiagnostic>()
        }

        "explicit type arguments within the F-bound" {
            validateModule(ord + "\n" + """
                intrinsic fn make<T : Ord<T>>() -> T
                fn test() {
                    x: Num = make::<Num>()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "explicit type arguments outside the F-bound" {
            validateModule(ord + "\n" + """
                intrinsic fn make<T : Ord<T>>() -> T
                fn test() {
                    make::<Bad>()
                }
            """.trimIndent())
                .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
        }

        "a bound mentioning another type parameter infers it" {
            validateModule(ord + "\n" + """
                intrinsic fn other<A, B : Ord<A>>(b: B) -> A
                fn test() {
                    x: Num = other(Num())
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "a bound mentioning another type parameter infers it without an expected result type" {
            validateModule(ord + "\n" + """
                intrinsic fn other<A, B : Ord<A>>(b: B) -> A
                fn test() {
                    x = other(Num())
                    y: Num = x
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "a static-bound mutability diagnostic uses settled type arguments" {
            validateModule(ord + "\n" + """
                class Box<E> {
                    fn boxed<T : mut Box<E>>(self, value: T) {}
                }
                fn test(b: Box<Num>, value: read Box<Bad>) {
                    b.boxed(value)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it::class shouldBe ValueNotAssignableDiagnostic::class
                    it.severity shouldBe Diagnostic.Severity.ERROR
                    val rendered = it.requiredLine()
                    rendered.contains("Box<read testmodule.Num>") shouldBe true
                    rendered.contains("Var(") shouldBe false
                }
        }

        "a diagnostic rendering preserves the mutability view of a type variable" {
            validateModule(ord + "\n" + """
                fn accept<T>(value: const T) {}
                fn test(value: mut Num) {
                    accept::<read Num>(value)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    val rendered = it.requiredLine()
                    rendered.contains("const testmodule.Num") shouldBe true
                    rendered.contains("Var(") shouldBe false
                }
        }

        "a diagnostic rendering preserves the narrowing view of a type variable" {
            validateModule(ord + "\n" + """
                fn accept<T>(value: T!) {}
                fn test(value: Num?) {
                    accept::<Num?>(value)
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    val rendered = it.requiredLine()
                    rendered.contains("testmodule.Num") shouldBe true
                    rendered.contains("Num?") shouldBe false
                    rendered.contains("Var(") shouldBe false
                }
        }

        "F-bounded class" {
            validateModule(ord + "\n" + """
                class Node<T : Ord<in T>> {
                    value: T = init
                    fn current<^m>(self: ^m _) -> ^m T {
                        return self.value
                    }
                }
                fn test() {
                    var n = Node(Num())
                    x: read Num = n.current()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "type argument outside the bound of an F-bounded class" {
            validateModule(ord + "\n" + """
                class Node<T : Ord<T>> {}
                fn test(n: Node<Bad>) {}
            """.trimIndent())
                .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
        }

        "member functions" - {
            val members = """
                class Box<E> {
                    value: E = init
                    fn below<T : E>(self, t: T) -> T {
                        return t
                    }
                    fn ordered<T : Ord<in E>>(self, t: T) -> T {
                        return t
                    }
                }
                class Calc {
                    fn max<T : Ord<in T>>(self, a: T, b: T) -> T {
                        return a
                    }
                }
            """.trimIndent()

            "an F-bounded type parameter of a member function is inferred" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(c: Calc) {
                        x: Num = c.max(Num(), Num())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "an argument outside the F-bound of a member function is rejected" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(c: Calc) {
                        c.max(Bad(), Num())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "a bound mentioning a type parameter of the class takes its type argument" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(b: Box<Num>) {
                        x: Num = b.below(Num())
                        y: Num = b.ordered(Num())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "an argument outside a bound mentioning a type parameter of the class is rejected" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(b: Box<Num>) {
                        b.below(Bad())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "a static-bound diagnostic uses the receiver's settled type argument" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(b: Box<Num>) {
                        b.ordered(Bad())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it::class shouldBe ValueNotAssignableDiagnostic::class
                        it.severity shouldBe Diagnostic.Severity.ERROR
                        val rendered = it.requiredLine()
                        rendered.contains("Ord<in read testmodule.Num>") shouldBe true
                        rendered.contains("Var(") shouldBe false
                    }
                    .shouldNotFind<UnsatisfiableTypeVariableConstraintsDiagnostic>()
            }

            "a static-bound diagnostic composes variant type arguments" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn test(b: Box<out Num>) {
                        b.ordered(Bad())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        val rendered = it.requiredLine()
                        rendered.contains("Nothing") shouldBe true
                        rendered.contains("in out") shouldBe false
                        rendered.contains("Var(") shouldBe false
                    }
            }

            "a static-bound diagnostic uses a type argument settled by a later argument" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn settle<E, T : Box<E>>(first: T, second: Box<E>) {}
                    fn test() {
                        settle(Bad(), Box::<Num>(Num()))
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        val rendered = it.requiredLine()
                        rendered.contains("Num") shouldBe true
                        rendered.contains("Var(E)") shouldBe false
                    }
            }

            "a static-bound diagnostic uses a type argument settled before a later error" {
                validateModule(ord + "\n" + members + "\n" + """
                    fn settle<E, T : Box<E>>(first: Box<E>, second: T) {}
                    fn test() {
                        settle(Box::<Num>(Num()), Bad())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        val rendered = it.requiredLine()
                        rendered.contains("Num") shouldBe true
                        rendered.contains("Var(E)") shouldBe false
                    }
            }
        }

        "intersection with an F-bound" {
            validateModule(ord + "\n" + """
                interface Named {}
                class NamedNum : Ord<NamedNum> & Named {
                    override fn compare(self, other: NamedNum) -> S32 {
                        return 0
                    }
                }
                fn pick<T : Named & Ord<in T>>(a: T) -> T {
                    return a
                }
                fn test() {
                    x: NamedNum = pick(NamedNum())
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "intersection with an F-bound, a component not met" {
            validateModule(ord + "\n" + """
                interface Named {}
                fn pick<T : Named & Ord<in T>>(a: T) -> T {
                    return a
                }
                fn test() {
                    pick(Num())
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }

        "a type parameter made nullable in its own bound" - {
            val nullableOrd = ord + "\n" + """
                class NOrd : Ord<NOrd?> {
                    override fn compare(self, other: NOrd?) -> S32 {
                        return 0
                    }
                }
                intrinsic fn max<T : Ord<in T?>>(a: T, b: T) -> T
            """.trimIndent()

            "is inferred" {
                validateModule(nullableOrd + "\n" + """
                    fn test() {
                        x: NOrd = max(NOrd(), NOrd())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "doesn't take an argument comparable to non-null values only" {
                validateModule(nullableOrd + "\n" + """
                    fn test() {
                        max(Num(), Num())
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
            }

            "takes explicit type arguments within the bound" {
                validateModule(nullableOrd + "\n" + """
                    fn test() {
                        x: NOrd = max::<NOrd>(NOrd(), NOrd())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "doesn't take explicit type arguments outside the bound" {
                validateModule(nullableOrd + "\n" + """
                    fn test() {
                        max::<Num>(Num(), Num())
                    }
                """.trimIndent())
                    .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
            }

            "in generic code" - {
                "takes a type parameter of the same bound" {
                    validateModule(nullableOrd + "\n" + """
                        fn test<E : Ord<in E?>>(e: E) {
                            x: E = max(e, e)
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "doesn't take a type parameter comparable to non-null values only" {
                    validateModule(nullableOrd + "\n" + """
                        fn test<E : Ord<in E>>(e: E) {
                            max(e, e)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }

                "doesn't take a possibly null type parameter" {
                    validateModule(nullableOrd + "\n" + """
                        fn test<E : Ord<in E?>?>(e: E) {
                            max(e, e)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }

                "takes a possibly null type parameter, narrowed" {
                    validateModule(nullableOrd + "\n" + """
                        fn test<E : Ord<in E?>?>(e: E) {
                            x: E = max(e!!, e!!)
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "doesn't take a narrowed type parameter comparable to non-null values only" {
                    validateModule(nullableOrd + "\n" + """
                        fn test<E : Ord<in E>?>(e: E) {
                            max(e!!, e!!)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }
            }
        }

        "a type parameter of a mutability given to it in its own bound" - {
            val mutableSelf = """
                interface Mk<E> {}
                class K : Mk<mut K> {}
                intrinsic fn make<T : Mk<mut T>>(t: T) -> T
            """.trimIndent()

            "is inferred" {
                validateModule(mutableSelf + "\n" + """
                    fn test(k: mut K, r: read K) {
                        x: mut K = make(k)
                        y: read K = make(r)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "in generic code" - {
                "takes a type parameter of the same bound" {
                    validateModule(mutableSelf + "\n" + """
                        fn test<U : Mk<mut U>>(u: U) {
                            x: U = make(u)
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "doesn't take a type parameter whose bound has it of no mutability given" {
                    validateModule(mutableSelf + "\n" + """
                        fn test<U : Mk<U>>(u: U) {
                            make(u)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }

                "doesn't take a subtype of a class that fixes the type argument" {
                    validateModule(mutableSelf + "\n" + """
                        fn test<U : K>(u: U) {
                            make(u)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }
            }
        }

        "a type parameter narrowed in its own bound" - {
            val narrowedOrd = ord + "\n" + """
                intrinsic fn pick<T : Ord<in T!>>(a: T) -> T
            """.trimIndent()

            "is inferred" {
                validateModule(narrowedOrd + "\n" + """
                    fn test() {
                        x: Num = pick(Num())
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "in generic code" - {
                "takes a type parameter of the same bound" {
                    validateModule(narrowedOrd + "\n" + """
                        fn test<U : Ord<in U!>>(u: U) {
                            x: U = pick(u)
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "takes a subtype of a class comparable to itself" {
                    validateModule(narrowedOrd + "\n" + """
                        fn test<U : Num>(u: U) {
                            x: U = pick(u)
                        }
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "doesn't take a possibly null type parameter" {
                    validateModule(narrowedOrd + "\n" + """
                        fn test<U : Ord<in U!>>(u: U?) {
                            pick(u)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>(allowMultiple = true)
                }
            }
        }

        "a type parameter cannot bound itself" - {
            "directly" {
                validateModule("fn f<T : T>() {}")
                    .shouldFind<TypeParameterBoundedByItselfDiagnostic>()
            }
            "nullable" {
                validateModule("fn f<T : T?>() {}")
                    .shouldFind<TypeParameterBoundedByItselfDiagnostic>()
            }
            "in an intersection" {
                validateModule("""
                    interface A {}
                    fn f<T : A & T>() {}
                """.trimIndent())
                    .shouldFind<TypeParameterBoundedByItselfDiagnostic>()
            }
        }
    }

    "regressions" - {
        "type argument unification with nullability" {
            validateModule("""
                class C<T> {}
                fn test<X>() {
                    v: C<X?> = C::<X?>()
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "a supertype check that comes back to itself fails, rather than not finishing" {
            validateModule("""
                interface Cn<T> {}
                class K : Cn<Cn<in K>> {}
                fn test(k: K) {
                    x: Cn<in K> = k
                }
            """.trimIndent())
                .shouldFind<CyclicSubtypeCheckDiagnostic>()
                .shouldNotFind<ValueNotAssignableDiagnostic>()
        }

        "a supertype check that comes back to itself through an F-bound fails, rather than not finishing" {
            validateModule("""
                interface Cn<T> {}
                fn test<T : Cn<Cn<in T>>>(t: T) {
                    x: Cn<in T> = t
                }
            """.trimIndent())
                .shouldFind<CyclicSubtypeCheckDiagnostic>() {
                    it shouldNotBe null
                }
                .shouldNotFind<ValueNotAssignableDiagnostic>()
        }

        "intersections whose components keep their nullability" - {
            "null as an argument is a value of every component" {
                validateModule("""
                    interface A {}
                    fn id<P>(x: A? & P) -> A? & P = x
                    fn test() -> A = id(null)
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }

            "inferred from a type argument" {
                validateModule("""
                    interface A {}
                    class Box<E> {}
                    fn g<P>(x: Box<A? & P>) {}
                    fn test(b: Box<A?>) {
                        g(b)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "a component instantiated to an in-variant type argument doesn't take null away" {
                validateModule("""
                    interface A {}
                    class H<P> {
                        v: A? & P = init
                    }
                    fn test(h: H<in A>) -> A = h.v
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }

            "in a type argument, a component instantiated to an in-variant type argument makes it in-variant" {
                validateModule("""
                    interface A {}
                    class Box<E> {}
                    class H<P> {
                        v: Box<A? & P> = init
                    }
                    fn test(h: H<in A>) -> Box<A> = h.v
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }
        }

        "the members of a value of a type parameter are those of its bound" - {
            "written" {
                validateModule("""
                    interface A {}
                    interface B {}
                    class Box<E> {
                        var value: E = init
                    }
                    fn test<T : mut Box<A>>(t: T, b: B) {
                        set t.value = b
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "written through an out-variant type argument" {
                validateModule("""
                    interface A {}
                    class Box<E> {
                        var value: E = init
                    }
                    fn test<T : mut Box<out A>>(t: T, a: A) {
                        set t.value = a
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "read, of a bound mentioning another type parameter" {
                validateModule("""
                    class Holder<X> {
                        value: X = init
                    }
                    fn unwrap<A, B : Holder<A>>(b: B) -> read A = b.value
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "a member written through a variantly bound type argument takes null only where it is declared nullable" - {
            "an intersection whose components keep their nullability" {
                validateModule("""
                    interface A {}
                    interface B {}
                    class Box<E> {
                        var value: E = init
                    }
                    class H<P, Q> {
                        var v: Box<P>? & Q = init
                    }
                    fn test(h: mut H<out A, out B?>) {
                        set h.v = null
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic>()
            }

            "a nullable type" {
                validateModule("""
                    interface A {}
                    class Box<E> {
                        var value: E = init
                    }
                    class H<P> {
                        var v: Box<P>? = init
                    }
                    fn test(h: mut H<out A>) {
                        set h.v = null
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "a variable without a lower bound, bounded by a type parameter of a variantly captured receiver, is the type the type argument reads as" - {
            "on its own" {
                validateModule("""
                    interface A {}
                    interface D {}
                    interface Mk<E> {
                        fn m<T : E>(self) -> T
                    }
                    fn test(k: Mk<out A>) {
                        r: D = k.m()
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.shouldBeInstanceOf<RootResolvedTypeReference>()
                    }
            }

            "intersected with its upper bound" {
                validateModule("""
                    interface A {}
                    interface D {}
                    class AI : A {}
                    class Box<E> {
                        var value: E = init
                    }
                    interface Mk<E> {
                        fn m<T : E>(self, sink: Box<in T>) -> T
                    }
                    fn test(k: Mk<out A>, sink: Box<AI>) {
                        r: D = k.m(sink)
                    }
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.shouldBeInstanceOf<RootResolvedTypeReference>()
                    }
            }
        }
    }
})

private fun Diagnostic.requiredLine(): String {
    return toString().lineSequence().first { line -> line.trimStart().startsWith("Required:") }
}
