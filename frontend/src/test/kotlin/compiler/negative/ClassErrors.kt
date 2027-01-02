package compiler.compiler.negative

import compiler.ast.type.NamedTypeReference
import compiler.diagnostic.AbstractInheritedFunctionNotImplementedDiagnostic
import compiler.diagnostic.ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic
import compiler.diagnostic.DecoratingMemberVariableWithNonReadTypeDiagnostic
import compiler.diagnostic.DecoratingMemberVariableWithoutConstructorInitializationDiagnostic
import compiler.diagnostic.DuplicateBaseTypeMemberDiagnostic
import compiler.diagnostic.DuplicateMemberVariableAttributeDiagnostic
import compiler.diagnostic.DuplicateSupertypeDiagnostic
import compiler.diagnostic.ExplicitOwnershipNotAllowedDiagnostic
import compiler.diagnostic.ExternalMemberFunctionDiagnostic
import compiler.diagnostic.IllegalAssignmentDiagnostic
import compiler.diagnostic.IllegalFunctionBodyDiagnostic
import compiler.diagnostic.IllegalSupertypeDiagnostic
import compiler.diagnostic.ImmediateVariantTypeArgumentOnSupertypeDiagnostic
import compiler.diagnostic.ImmediateWildcardTypeArgumentOnSupertypeDiagnostic
import compiler.diagnostic.IncompatibleReturnTypeOnOverrideDiagnostic
import compiler.diagnostic.OverrideTypeParametersMismatchDiagnostic
import compiler.diagnostic.MissingFunctionBodyDiagnostic
import compiler.diagnostic.MissingVariableTypeDiagnostic
import compiler.diagnostic.MultipleClassConstructorsDiagnostic
import compiler.diagnostic.MutabilityOnSupertypeDiagnostic
import compiler.diagnostic.RedundantMutabilityOnSupertypeDiagnostic
import compiler.diagnostic.MultipleClassDestructorsDiagnostic
import compiler.diagnostic.NarrowingParameterTypeOverrideDiagnostic
import compiler.diagnostic.NonVirtualMemberFunctionWithReceiverDiagnostic
import compiler.diagnostic.NotAllMemberVariablesInitializedDiagnostic
import compiler.diagnostic.OverloadSetHasNoDisjointParameterDiagnostic
import compiler.diagnostic.OverrideDropsNothrowDiagnostic
import compiler.diagnostic.StaticFunctionDeclaredOverrideDiagnostic
import compiler.diagnostic.SuperFunctionForOverrideNotFoundDiagnostic
import compiler.diagnostic.TypeArgumentOutOfBoundsDiagnostic
import compiler.diagnostic.TypeParameterNameConflictDiagnostic
import compiler.diagnostic.TypeParameterUnavailableWithoutReceiverDiagnostic
import compiler.diagnostic.UndeclaredOverrideDiagnostic
import compiler.diagnostic.UndefinedIdentifierDiagnostic
import compiler.diagnostic.UnknownTypeDiagnostic
import compiler.diagnostic.UnsupportedDeclarationSiteVarianceDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.UseOfUninitializedClassMemberVariableDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.lexer.Keyword
import io.kotest.core.spec.style.FreeSpec
import io.kotest.inspectors.forAll
import io.kotest.matchers.collections.haveSize
import io.kotest.matchers.collections.shouldBeSingleton
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.kotest.matchers.types.shouldBeInstanceOf

class ClassErrors : FreeSpec({
    "duplicate member" {
        validateModule("""
            class X {
                a: S32
                b: S32
                a: Bool
            }
        """.trimIndent())
            .shouldFind<DuplicateBaseTypeMemberDiagnostic> {
                it.duplicates should haveSize(2)
                it.duplicates.forAll {
                    it.name shouldBe "a"
                }
            }
    }

    "unknown declared member type" {
        validateModule("""
            class X {
                a: Foo
            }
        """.trimIndent())
            .shouldFind<UnknownTypeDiagnostic>()
    }

    "member type not declared, initialized by a constructor parameter" {
        validateModule("""
            class X {
                a = init
            }
        """.trimIndent())
            .shouldFind<MissingVariableTypeDiagnostic> {
                it.variableName shouldBe "a"
            }
    }

    "calling a constructor with incorrect argument types" {
        validateModule("""
            class X {
                a: S32 = init
            }
            
            fn foo() {
                x = X(true)
            }
        """.trimIndent())
            .shouldFind<ValueNotAssignableDiagnostic>()
    }

    "calling a hypothetical constructor of a non-existent type" {
        validateModule("""
            x = Nonexistent()
        """.trimIndent())
    }

    "member variables" - {
        "class member variables must be initialized" {
            validateModule("""
                class Foo {
                    x: S32
                }
            """.trimIndent())
                .shouldFind<ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic>()
        }

        "members can be initialized in the custom constructor by assignment" {
            validateModule("""
                class Foo {
                    x: S32
                    
                    nothrow constructor {
                        set self.x = 3
                    }
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "cannot declare ownership" {
            validateModule("""
                class Foo {
                    borrow x: S32 = 0
                }
            """.trimIndent())
                .shouldFind<ExplicitOwnershipNotAllowedDiagnostic>()
        }

        "decorated members" - {
            "the object has the mutability of the decorated value" - {
                val w = """
                    class X {
                        var n: S32 = 0
                    }
                    class W {
                        decorates var value: X = init
                    }
                """.trimIndent()

                "a mut one makes a mut object, through which it is mut" {
                    validateModule("""
                        $w
                        fn make(x: mut X) -> mut X {
                            w: mut W = W(x)
                            return w.value
                        }
                    """.trimIndent()) should haveNoDiagnostics()
                }

                "a const one makes a const object" {
                    validateModule("""
                        $w
                        fn make(c: const X) -> mut W {
                            return W(c)
                        }
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }

                "also when assigned right away" {
                    validateModule("""
                        $w
                        fn make(c: const X) {
                            w: mut W = W(c)
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>()
                }

                "through a read object it is read" {
                    validateModule("""
                        $w
                        fn valueOf(w: read W) -> mut X = w.value
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }

                "writing takes the mutability of the object" {
                    validateModule("""
                        $w
                        fn put(w: mut W, r: read X) {
                            set w.value = r
                        }
                    """.trimIndent())
                        .shouldFind<ValueNotAssignableDiagnostic>()
                }

                "of a type parameter: a const one stays const" {
                    validateModule("""
                        class X {}
                        class Holder<T> {
                            decorates value: T = init
                        }
                        fn leak(h: mut Holder<const X>) -> mut X {
                            return h.value
                        }
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }

                "of a type parameter: it is tied, too" {
                    validateModule("""
                        class X {}
                        class Holder<T> {
                            decorates value: T = init
                        }
                        fn make(x: read X) -> mut Holder<read X> = Holder(x)
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }
            }

            "duplicate decorates keyword" {
                validateModule("""
                    interface A {}
                    class Test {
                        decorates decorates n: A = init
                    }
                """.trimIndent())
                    .shouldFind<DuplicateMemberVariableAttributeDiagnostic> {
                        it.duplicates.forAll {
                            it.keyword shouldBe Keyword.DECORATES
                        }
                    }
            }

            "decorates on non-constructor-initialized member" {
                validateModule("""
                    class A {}
                    class Test {
                        decorates n: A = A()
                    }
                """.trimIndent())
                    .shouldFind<DecoratingMemberVariableWithoutConstructorInitializationDiagnostic> {
                        it.memberVariable.name.value shouldBe "n"
                    }
            }

            "decorates combined with non-read type" - {
                "with mut" {
                    validateModule("""
                        class A {}
                        class Test {
                            decorates n: mut A = init
                        }
                    """.trimIndent())
                        .shouldFind<DecoratingMemberVariableWithNonReadTypeDiagnostic>()
                }

                "with const" {
                    validateModule("""
                        class A {}
                        class Test {
                            decorates n: const A = init
                        }
                    """.trimIndent())
                        .shouldFind<DecoratingMemberVariableWithNonReadTypeDiagnostic>()
                }

                "with own" {
                    validateModule("""
                        class A {}
                        class Test {
                            decorates n: own A = init
                        }
                    """.trimIndent())
                        .shouldFind<DecoratingMemberVariableWithNonReadTypeDiagnostic>()
                }

                "mutability not mentioned explicitly is okay (inferred to read, not const)" {
                    validateModule("""
                        interface N {}
                        class W {
                            decorates n: N = init
                        }
                    """.trimIndent())
                        .shouldNotFind<DecoratingMemberVariableWithNonReadTypeDiagnostic>()
                }
            }

            "cannot use decorated member as mut nor const in constructor" {
                validateModule("""
                    interface N {}
                    token class W {
                        decorates n: N = init
                        
                        constructor {
                            useMut(self.n)
                        }
                    }
                    intrinsic fn useMut(borrow n: mut N)
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "read testmodule.N"
                        it.targetType.toString() shouldBe "mut testmodule.N"
                    }

                validateModule("""
                    interface N {}
                    token class W {
                        decorates n: N = init
                        
                        constructor {
                            useConst(self.n)
                        }
                    }
                    intrinsic fn useConst(borrow n: const N)
                """.trimIndent())
                    .shouldFind<ValueNotAssignableDiagnostic> {
                        it.sourceType.toString() shouldBe "read testmodule.N"
                        it.targetType.toString() shouldBe "const testmodule.N"
                    }
            }
        }
    }

    "member functions" - {
        "must have a body" {
            validateModule("""
                class Test {
                    fn test(self)
                }
            """.trimIndent())
                .shouldFind<MissingFunctionBodyDiagnostic>()
        }

        "intrinsic must not have a body" {
            validateModule("""
                class Test {
                    intrinsic fn test(self) {}
                }
            """.trimIndent())
                .shouldFind<IllegalFunctionBodyDiagnostic>()
        }

        "cannot be external" - {
            "on class" {
                validateModule("""
                    class Test {
                        external(C) nothrow fn foo()
                    }
                """.trimIndent())
                    .shouldFind<ExternalMemberFunctionDiagnostic>()
            }

            "on interface" {
                validateModule("""
                    interface Test {
                        external(C) nothrow fn foo()
                    }
                """.trimIndent())
                    .shouldFind<ExternalMemberFunctionDiagnostic>()
            }
        }

        "must implement all abstract supertype functions" - {
            "single degree of inheritance" {
                validateModule("""
                    interface Animal {
                        fn makeSound(self)
                    }
                    class Dog : Animal {}
                """.trimIndent())
                    .shouldFind<AbstractInheritedFunctionNotImplementedDiagnostic>()

                validateModule("""
                    interface A<T> {
                        fn foo(self, p: T)
                    }
                    class C : A<S32> {
                        
                    }
                """.trimIndent())
                    .shouldFind<AbstractInheritedFunctionNotImplementedDiagnostic>()
            }

            "two degrees of inheritance" - {
                "no type parameters" {
                    validateModule("""
                        interface Animal {
                            fn makeSound(self)
                        }
                        interface QuadraPede : Animal {}
                        class Dog : QuadraPede {}
                    """.trimIndent())
                        .shouldFind<AbstractInheritedFunctionNotImplementedDiagnostic>()
                }

                "with type parameters" {
                    validateModule("""
                        interface A<T> {
                            fn foo(self, p: T)
                        }
                        interface B : A<S32> {}
                        class C : B {
                            
                        }
                    """.trimIndent())
                        .shouldFind<AbstractInheritedFunctionNotImplementedDiagnostic>()
                }
            }
        }

        "overriding X nothrow" - {
            "if super fn is nothrow, override must be nothrow, too" {
                validateModule("""
                    interface I {
                        nothrow fn foo(self)
                    }
                    class Test : I {
                        override fn foo(self) {}
                    }
                """.trimIndent())
                    .shouldFind<OverrideDropsNothrowDiagnostic>()
            }
        }

        "if receiver declared, owner type must be assignable" {
            validateModule("""
                class Test {
                    fn foo(self: S32) {}
                }
            """.trimIndent())
                .shouldFind<NonVirtualMemberFunctionWithReceiverDiagnostic>()

            validateModule("""
                class Test {
                    fn foo<S>(self: S32) {}
                }
            """.trimIndent())
                .shouldFind<NonVirtualMemberFunctionWithReceiverDiagnostic>()

            validateModule("""
                interface Foo {
                    fn erroneous<S>(self: S)
                }
                class Sub : Foo {
                
                }
            """.trimIndent())
                .shouldFind<NonVirtualMemberFunctionWithReceiverDiagnostic>()
                .shouldNotFind<AbstractInheritedFunctionNotImplementedDiagnostic>()
        }
    }

    "constructor" - {
        "can only declare one" {
            validateModule("""
                class Foo {
                    constructor {
                    }
                    constructor {
                    }
                }
            """.trimIndent())
                .shouldFind<MultipleClassConstructorsDiagnostic>()
        }

        "member variable uninitialized" - {
            "constructor cannot use that member variable" {
                validateModule("""
                    class Foo {
                        x: S32
                        y: S32 = 2
                        
                        constructor {
                            doSomething(self.y)
                            doSomething(self.x)
                            set self.x = 3
                            doSomething(self.x)
                        }
                    }
                    
                    fn doSomething(p: S32) {}
                """.trimIndent())
                    .shouldFind<UseOfUninitializedClassMemberVariableDiagnostic> {
                        it.member.name.value shouldBe "x"
                    }
            }

            "constructor cannot use self" {
                validateModule("""
                    class Foo {
                        x: S32
                        y: S32 = 2
                        
                        constructor {
                            doSomething(self)
                            set self.x = 3
                            doSomething(self)
                        }
                    }
                    
                    fn doSomething(p: Foo) {}
                """.trimIndent())
                    .shouldFind<NotAllMemberVariablesInitializedDiagnostic> {
                        it.uninitializedMembers.shouldBeSingleton().single().name.value shouldBe "x"
                    }
            }
        }

        "constructor must initialize all member variables" {
            validateModule("""
                class Foo {
                    x: S32
                    y: S32
                    
                    constructor {
                        set self.x = 1
                    }
                }
            """.trimIndent())
                .shouldFind<ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic> {
                    it.memberDeclaration.name.value shouldBe "y"
                }
        }

        "initialization after branches that may throw" - {
            "a throwing branch plus an initializing other branch is accepted" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        x: S32

                        constructor {
                            if self.cond {
                                throw makeEx()
                            } else {
                                set self.x = 3
                            }
                        }
                    }
                    intrinsic fn makeEx() -> own Throwable
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "a write before a caught throw remains in the member initialization join" {
                validateModule("""
                    intrinsic fn makeEx() -> own Throwable
                    class Foo {
                        x: S32

                        constructor {
                            try {
                                set self.x = 1
                                throw makeEx()
                            } catch e {
                            }
                            set self.x = 2
                        }
                    }
                """.trimIndent())
                    .shouldFind<IllegalAssignmentDiagnostic> {
                        it.message shouldContain "may already have been initialized"
                    }
            }

            "initialization on every throwing path is accepted" {
                validateModule("""
                    intrinsic fn cond() -> Bool
                    intrinsic fn makeEx() -> own Throwable
                    class Foo {
                        x: S32

                        constructor {
                            if cond() {
                                set self.x = 1
                                throw makeEx()
                            } else {
                                set self.x = 2
                                throw makeEx()
                            }
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "missing initialization on a throwing path is accepted when no path completes normally" {
                validateModule("""
                    intrinsic fn cond() -> Bool
                    intrinsic fn makeEx() -> own Throwable
                    class Foo {
                        x: S32

                        constructor {
                            if cond() {
                                throw makeEx()
                            } else {
                                set self.x = 2
                                throw makeEx()
                            }
                        }
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "a normally completing path without initialization remains diagnosed" {
                validateModule("""
                    intrinsic fn cond() -> Bool
                    intrinsic fn makeEx() -> own Throwable
                    class Foo {
                        x: S32

                        constructor {
                            if cond() {
                                set self.x = 1
                                throw makeEx()
                            } else {
                            }
                        }
                    }
                """.trimIndent())
                    .shouldFind<ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic> {
                        it.memberDeclaration.name.value shouldBe "x"
                    }
            }

            "a path that may complete normally without initialization remains diagnosed" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        other: Bool = init
                        x: S32

                        constructor {
                            if self.cond {
                                if self.other {
                                    throw makeEx()
                                }
                            } else {
                                set self.x = 3
                            }
                        }
                    }
                    intrinsic fn makeEx() -> own Throwable
                """.trimIndent())
                    .shouldFind<ClassMemberVariableNotInitializedDuringObjectConstructionDiagnostic> {
                        it.memberDeclaration.name.value shouldBe "x"
                    }
            }
        }

        "member variable has maybe been initialized" - {
            "constructor cannot use that member variable" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        x: S32
                        
                        constructor {
                            if self.cond {
                                set self.x = 3
                            }
                            doSomething(self.x)
                        }
                    }
                    
                    fn doSomething(p: S32) {}
                """.trimIndent())
                    .shouldFind<UseOfUninitializedClassMemberVariableDiagnostic> {
                        it.member.name.value shouldBe "x"
                    }
            }

            "constructor cannot use self" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        x: S32
                        
                        constructor {
                            if self.cond {
                                set self.x = 3
                            }
                            doSomething(self)
                        }
                    }
                    
                    fn doSomething(p: Foo) {}
                """.trimIndent())
                    .shouldFind<NotAllMemberVariablesInitializedDiagnostic> {
                        it.uninitializedMembers should haveSize(1)
                        it.uninitializedMembers.single().name.value shouldBe "x"
                    }
            }

            "interaction with while loops" - {
                "cannot initialize single-assignment variable in loop" {
                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                while random() {
                                    set self.x = 5
                                }
                            }
                        }
                        intrinsic fn random() -> Bool
                    """.trimIndent())
                        .shouldFind<IllegalAssignmentDiagnostic>()

                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                while random() {
                                    y = 3
                                    set self.x = 5
                                }
                            }
                        }
                        intrinsic fn random() -> Bool
                    """.trimIndent())
                        .shouldFind<IllegalAssignmentDiagnostic>()
                }

                "execution uncertainty of loops doesn't persist to code after the loop" {
                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                while random() {
                                    unrelated = 3
                                }
                                set self.x = 5
                                y = self.x
                            }
                        }
                        intrinsic fn random() -> Bool
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }
            }

            "interaction with foreach loops" - {
                "cannot initialize single-assignment variable in loop" {
                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                foreach i in getSomeArray() {
                                    set self.x = 5
                                }
                            }
                        }
                        intrinsic fn getSomeArray() -> Array<S33>
                    """.trimIndent())
                        .shouldFind<IllegalAssignmentDiagnostic>()

                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                foreach i in getSomeArray() {
                                    y = 3
                                    set self.x = 5
                                }
                            }
                        }
                        intrinsic fn getSomeArray() -> Array<S33>
                    """.trimIndent())
                        .shouldFind<IllegalAssignmentDiagnostic>()
                }

                "execution uncertainty of loops doesn't persist to code after the loop" {
                    validateModule("""
                        class Foo {
                            x: S32
                            constructor {
                                foreach i in getSomeArray() {
                                    unrelated = 3
                                }
                                set self.x = 5
                                y = self.x
                            }
                        }
                        intrinsic fn getSomeArray() -> Array<S32>
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }
            }
        }

        "member variable has been initialized in two different ways" - {
            "constructor can use that member variable" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        x: S32
                        
                        constructor {
                            if self.cond {
                                set self.x = 3
                            } else {
                                set self.x = 4
                            }
                            doSomething(self.x)
                        }
                    }
                    
                    fn doSomething(p: S32) {}
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "constructor can use self" {
                validateModule("""
                    class Foo {
                        cond: Bool = init
                        x: S32
                        
                        constructor {
                            if self.cond {
                                set self.x = 3
                            } else {
                                set self.x = 4
                            }
                            doSomething(self)
                        }
                    }
                    
                    fn doSomething(borrow p: Foo) {}
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "single-assignment member variable" - {
            "assigned twice linearly" {
                validateModule("""
                    class Foo {
                        x: S32
                        constructor {
                            set self.x = 1
                            set self.x = 2
                        }
                    }
                """.trimIndent())
                    .shouldFind<IllegalAssignmentDiagnostic>()
            }

            "assigned in a loop" {
                validateModule("""
                    class Foo {
                        x: S32
                        constructor {
                            while random() {
                                set self.x = 3
                            }
                        }
                    }
                    intrinsic fn random() -> Bool
                """.trimIndent())
                    .shouldFind<IllegalAssignmentDiagnostic>()
            }
        }

        "cannot access generated parameters for init-variables" {
            validateModule("""
                class A {
                    x: String = init
                    y: String
                    constructor {
                        set self.y = x
                    }
                }
            """.trimIndent())
                .shouldFind<UndefinedIdentifierDiagnostic> {
                    it.expr.value shouldBe "x"
                }

            validateModule("""
                class A {
                    x: String = init
                    y: String = x
                }
            """.trimIndent())
                .shouldFind<UndefinedIdentifierDiagnostic> {
                    it.expr.value shouldBe "x"
                }
        }
    }

    "destructor" - {
        "can only declare one" {
            validateModule("""
                class Foo {
                    destructor {
                    }
                    destructor {
                    }
                }
            """.trimIndent())
                .shouldFind<MultipleClassDestructorsDiagnostic>()
        }
    }

    "generics" - {
        "type parameter with unresolvable bound" {
            validateModule("""
                class X<T : Bla> {}
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic> {
                    it.erroneousReference.simpleName shouldBe "Bla"
                }
        }

        "duplicate type parameters" {
            validateModule("""
                class Test<T, T> {}
            """.trimIndent())
                .shouldFind<TypeParameterNameConflictDiagnostic>()
        }

        "type parameter name clashes with top level type" {
            validateModule("""
                class Test<S32> {}
            """.trimIndent())
                .shouldFind<TypeParameterNameConflictDiagnostic>()
        }

        "member functions cannot re-declare type parameters declared on class level" {
            validateModule("""
                class Test<T> {
                    fn foo<T>() {}
                }
            """.trimIndent())
                .shouldFind<TypeParameterNameConflictDiagnostic>()
        }

        "type parameters of the type are not available in member functions without a receiver" - {
            "in the signature" {
                validateModule("""
                    class Box<T> {
                        fn wrap(value: T) -> Box<T> = Box(value)
                    }
                """.trimIndent())
                    .shouldFind<TypeParameterUnavailableWithoutReceiverDiagnostic>(allowMultiple = true) {
                        it.parameter.name.value shouldBe "T"
                    }
                    .shouldNotFind<UnknownTypeDiagnostic>()
            }

            "in the body" {
                validateModule("""
                    class Box<T> {
                        fn holds(borrow value: Any?) -> Bool = value is T
                    }
                """.trimIndent())
                    .shouldFind<TypeParameterUnavailableWithoutReceiverDiagnostic> {
                        it.parameter.name.value shouldBe "T"
                    }
                    .shouldNotFind<UnknownTypeDiagnostic>()
            }

            "in the bound of a type parameter of the function" {
                validateModule("""
                    class Box<T> {
                        fn foo<U : T>() {}
                    }
                """.trimIndent())
                    .shouldFind<TypeParameterUnavailableWithoutReceiverDiagnostic>()
            }

            "in an interface" {
                validateModule("""
                    interface Seq<E> {
                        fn hasElement(borrow value: Any?) -> Bool = value is E
                    }
                """.trimIndent())
                    .shouldFind<TypeParameterUnavailableWithoutReceiverDiagnostic> {
                        it.parameter.name.value shouldBe "E"
                    }
            }

            "the type parameter is not a type variable of the invocation" {
                validateModule("""
                    class Box<T> {
                        v: T = init
                        fn wrap<U>(value: U) -> Box<U> = Box(value)
                    }
                    fn test() -> Box<S32> = Box.wrap::<S32>(3)
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "with a receiver they are available" {
                validateModule("""
                    class Box<T> {
                        v: T = init
                        fn holds(self, borrow value: Any?) -> Bool = value is T
                        fn rewrap(self: mut _) -> Box<T> = Box(self.v)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }
        }

        "declaration-site variance is not supported" {
            validateModule("""
                class Foo<out T> {}
            """.trimIndent())
                .shouldFind<UnsupportedDeclarationSiteVarianceDiagnostic>()

            validateModule("""
                class Foo<in T> {}
            """.trimIndent())
                .shouldFind<UnsupportedDeclarationSiteVarianceDiagnostic>()
        }
    }

    "supertypes" - {
        "cannot inherit from other class" {
            validateModule("""
                class A {}
                class B : A {}
            """.trimIndent())
                .shouldFind<IllegalSupertypeDiagnostic> {
                    it.supertype.shouldBeInstanceOf<NamedTypeReference>().simpleName shouldBe "A"
                }
        }

        "cannot inherit from own type parameter" {
            validateModule("""
                class A<T> : T {}
            """.trimIndent())
                .shouldFind<IllegalSupertypeDiagnostic> {
                    it.supertype.shouldBeInstanceOf< NamedTypeReference>().simpleName shouldBe "T"
                }
        }

        "wildcard as immediate argument to supertype declaration" {
            validateModule("""
                interface I<T> {}
                class C : I<*> {}
            """.trimIndent())
                .shouldFind<ImmediateWildcardTypeArgumentOnSupertypeDiagnostic>()

            validateModule("""
                interface I<T> {}
                interface J<T> {}
                class C : I<J<*>> {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "variance on an immediate argument to supertype declaration" {
            validateModule("""
                interface A {}
                interface I<T> {}
                class C : I<in A> {}
            """.trimIndent())
                .shouldFind<ImmediateVariantTypeArgumentOnSupertypeDiagnostic>()

            validateModule("""
                interface A {}
                interface I<T> {}
                class C : I<out A> {}
            """.trimIndent())
                .shouldFind<ImmediateVariantTypeArgumentOnSupertypeDiagnostic>()

            validateModule("""
                interface A {}
                interface I<T> {}
                interface J<T> {}
                class C : I<J<out A>> {}
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "immediate argument to supertype declaration out of bounds" {
            validateModule("""
                interface I<T : const Any?> {}
                class C : I<Array<S32>> {}
            """.trimIndent())
                .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()

            validateModule("""
                interface I<T : const Any> {}
                class C : I<out Array<S32>> {}
            """.trimIndent())
                .shouldFind<TypeArgumentOutOfBoundsDiagnostic>()
                .shouldFind<ImmediateVariantTypeArgumentOnSupertypeDiagnostic>()
        }

        "overriding a function of a supertype with type arguments" - {
            val types = """
                interface A {}
                class B : A {}
                class Box<T> {
                    v: T = init
                }
                interface Consumer<T> {
                    fn consume(self, p: T)
                }
            """.trimIndent()

            "takes the parameter types with the type arguments in place" {
                validateModule(types + "\n" + """
                    class H : Consumer<B> {
                        override fn consume(self, p: B) {}
                    }
                    class G<T> : Consumer<Box<T>> {
                        override fn consume(self, p: Box<T>) {}
                    }
                    fn use(h: H, g: G<B>, box: Box<B>) {
                        h.consume(B())
                        g.consume(box)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "through two supertypes" {
                validateModule(types + "\n" + """
                    interface BoxConsumer<E> : Consumer<Box<E>> {}
                    class G : BoxConsumer<B> {
                        override fn consume(self, p: Box<B>) {}
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "doesn't take other parameter types" {
                validateModule(types + "\n" + """
                    class H : Consumer<B> {
                        override fn consume(self, p: A) {}
                    }
                """.trimIndent())
                    .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }
        }

        "duplicate inheritance from same base type" {
            validateModule("""
                interface A {}
                class B : A & A {}
            """.trimIndent())
                .shouldFind<DuplicateSupertypeDiagnostic> {
                    it.supertype.simpleName shouldBe "A"
                }
        }

        "mutability on a supertype other than const" {
            validateModule("""
                interface A {}
                class B : mut A {}
            """.trimIndent())
                .shouldFind<MutabilityOnSupertypeDiagnostic> {
                    it.supertype.simpleName shouldBe "A"
                }
        }

        "own on a supertype" {
            validateModule("""
                interface A {}
                class B : own A {}
            """.trimIndent())
                .shouldFind<MutabilityOnSupertypeDiagnostic>()
        }

        "read on a supertype is redundant" {
            validateModule("""
                interface A {}
                class B : read A {}
            """.trimIndent())
                .shouldFind<RedundantMutabilityOnSupertypeDiagnostic> {
                    it.supertype.simpleName shouldBe "A"
                }
        }

        "const on more than one supertype is redundant" {
            validateModule("""
                interface A {}
                interface B {}
                class C : const A & const B {}
            """.trimIndent())
                .shouldFind<RedundantMutabilityOnSupertypeDiagnostic> {
                    it.supertype.simpleName shouldBe "B"
                }
        }

        "const on a supertype that is const already is redundant" {
            validateModule("""
                interface A : const Any {}
                class B : const A {}
            """.trimIndent())
                .shouldFind<RedundantMutabilityOnSupertypeDiagnostic> {
                    it.supertype.simpleName shouldBe "A"
                    it.reason shouldBe "A is const already"
                }
        }

        "unknown supertype" {
            validateModule("""
                class Test : Foo {}
            """.trimIndent())
                .shouldFind<UnknownTypeDiagnostic> {
                    it.erroneousReference.simpleName shouldBe "Foo"
                }
        }

        "supertype with type argument out of bounds".config(enabled = false) {
            // TODO: enable once inheriting with generics is implements
            validateModule("""
                interface A {}
                interface Foo<T : A> {}
                class Test : Foo<String> {}
            """.trimIndent())
                .shouldFind<TypeArgumentOutOfBoundsDiagnostic> {
                    it.argument.simpleName shouldBe "String"
                }
        }
    }

    "overriding" - {
        "static functions cannot override" {
            validateModule("""
                interface I {
                    fn foo()
                }
                class C : I {
                    override fn foo()
                }
            """.trimIndent())
                .shouldFind<StaticFunctionDeclaredOverrideDiagnostic>()
        }

        "override must be declared" {
            validateModule("""
                interface I {
                    fn foo(self)
                }
                class C : I {
                    fn foo(self) {
                    }
                }
            """.trimIndent())
                .shouldFind<UndeclaredOverrideDiagnostic>()
                // this could happen if the inherited and the subtype-declared function are considered different
                // and thus clash in the overload-set
                .shouldNotFind<OverloadSetHasNoDisjointParameterDiagnostic>()
        }

        "actually overrides nothing" {
            validateModule("""
                interface I {
                    fn foo(self, p: S32)
                }
                class C : I {
                    override fn foo(self, p: String) {
                    }
                }
            """.trimIndent())
                .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
        }

        "erroneous signature types" - {
            "Missing return type" {
                validateModule("""
                    class C {
                        override intrinsic fn foo(self) -> Missing
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "Array<Missing> return type" {
                validateModule("""
                    class C {
                        override intrinsic fn foo(self) -> Array<Missing>
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "erroneous parameter type" {
                validateModule("""
                    class C {
                        override intrinsic fn foo(self, value: Missing)
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "erroneous inferred return type" {
                validateModule("""
                    class C {
                        override fn foo(self) = missing
                    }
                """.trimIndent())
                    .shouldFind<UndefinedIdentifierDiagnostic> {
                        it.expr.value shouldBe "missing"
                    }
                    .shouldNotFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "erroneous generic bound" {
                validateModule("""
                    class C<T : Missing> {
                        override intrinsic fn foo(self) -> T
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "erroneous generic bound with a single-expression return" {
                validateModule("""
                    interface Super<T> {
                        fn foo(self) -> T
                    }
                    class C<T : Missing> : Super<T> {
                        override fn foo(self) -> T = ""
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<ReturnTypeMismatchDiagnostic>()
            }

            "erroneous generic bound with a full-body return" {
                validateModule("""
                    interface Super<T> {
                        fn foo(self) -> T
                    }
                    class C<T : Missing> : Super<T> {
                        override fn foo(self) -> T {
                            return ""
                        }
                    }
                """.trimIndent())
                    .shouldFind<UnknownTypeDiagnostic> {
                        it.erroneousReference.simpleName shouldBe "Missing"
                    }
                    .shouldNotFind<ReturnTypeMismatchDiagnostic>()
            }

            "valid generic bound return mismatch controls" - {
                "single-expression return" {
                    validateModule("""
                        interface Super<T> {
                            fn foo(self) -> T
                        }
                        class C<T : Any> : Super<T> {
                            override fn foo(self) -> T = ""
                        }
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }

                "full-body return" {
                    validateModule("""
                        interface Super<T> {
                            fn foo(self) -> T
                        }
                        class C<T : Any> : Super<T> {
                            override fn foo(self) -> T {
                                return ""
                            }
                        }
                    """.trimIndent())
                        .shouldFind<ReturnTypeMismatchDiagnostic>()
                }
            }

            "valid no-override controls" - {
                "with an inferred return type" {
                    validateModule("""
                        class C {
                            override fn foo(self) = 1
                        }
                    """.trimIndent())
                        .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
                }

                "with a valid generic bound" {
                    validateModule("""
                        class C<T : Any> {
                            override intrinsic fn foo(self) -> T
                        }
                    """.trimIndent())
                        .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
                }

                "without an explicit return type" {
                    validateModule("""
                        class C {
                            override fn foo(self) {}
                        }
                    """.trimIndent())
                        .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
                }

                "with an explicit return type" {
                    validateModule("""
                        class C {
                            override intrinsic fn foo(self) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
                }
            }
        }

        "widening the type of a parameter does not count as overriding" {
            validateModule("""
                interface I {
                    fn foo(self, p1: S32)
                }
                class C : I {
                    override fn foo(self, p1: Any) {}
                }
            """.trimIndent())
                .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
        }

        "narrowing the type of the receiver parameter" - {
            "narrowing to subtype on the basetype is ok" {
                validateModule("""
                    interface I {
                        fn foo(self)
                    }
                    class C : I {
                        override fn foo(self: C) {}
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "narrowing further than the subtype is not ok" {
                validateModule("""
                    interface I {
                        fn foo(self)
                    }
                    interface Extra {}
                    class C : I {
                        override fn foo(self: C & Extra) {}
                    }
                """.trimIndent())
                    .shouldFind<NarrowingParameterTypeOverrideDiagnostic>()
            }

            "narrowing mutability of the receiver is not ok" {
                validateModule("""
                    interface I {
                        fn foo(self)
                    }
                    
                    class C : I {
                        override fn foo(self: mut C) {}
                    }
                """.trimIndent())
                    .shouldFind<NarrowingParameterTypeOverrideDiagnostic>()
            }

            "narrowing by mutability on type parameters is not ok" {
                validateModule("""
                    interface A {
                        fn foo(self)
                    }
                    interface B {}
                    class C<T : read B> : A {
                        override fn foo(self: C<mut B>) {}
                    }
                """.trimIndent())
                    .shouldFind<NarrowingParameterTypeOverrideDiagnostic>()
            }

            "narrowing by basetype of type parameters is not ok" {
                validateModule("""
                    interface A {}
                    interface B : A {}
                    
                    interface I {
                        fn foo(self)
                    }
                    class C<T : A> : I {
                        override fn foo(self: C<B>) {}
                    }
                """.trimIndent())
                    .shouldFind<NarrowingParameterTypeOverrideDiagnostic>()
            }
        }

        "preclusion" - {
            "member functions precluded from inheritance need not be implemented" {
                validateModule("""
                    interface I<T> {
                        fn foo(self: I<S32>)
                    }
                    class C : I<U64> {
                        
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "member functions precluded from inheritance cannot be overridden" {
                validateModule("""
                    interface I<T> {
                        fn foo(self: I<S32>)
                    }
                    class C : I<U64> {
                        override fn foo(self) {}                        
                    }
                """)
                    .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }
        }

        "return type not compatible" {
            validateModule("""
                interface I {
                    fn foo(self) -> S32
                }
                class C : I {
                    override fn foo(self) -> String {
                        return ""
                    }
                }
            """.trimIndent())
                .shouldFind<IncompatibleReturnTypeOnOverrideDiagnostic>()
        }

        "with type parameters of its own" - {
            "matched by position" {
                validateModule("""
                    interface I {
                        fn m<T>(self, t: T) -> T
                    }
                    class C : I {
                        override fn m<U>(self, t: U) -> U = t
                    }
                """.trimIndent()) should haveNoDiagnostics()
            }

            "a different number" {
                validateModule("""
                    interface I {
                        fn m<T>(self, t: T) -> T
                    }
                    class C : I {
                        override fn m<U, V>(self, t: U) -> U = t
                    }
                """.trimIndent())
                    .shouldFind<SuperFunctionForOverrideNotFoundDiagnostic>()
            }

            "a narrower bound" {
                validateModule("""
                    interface I {
                        fn m<T>(self, t: T) -> T
                    }
                    class C : I {
                        override fn m<U : S32>(self, t: U) -> U = t
                    }
                """.trimIndent())
                    .shouldFind<OverrideTypeParametersMismatchDiagnostic>()
            }

            "a mutability parameter for a type parameter" {
                validateModule("""
                    interface I {
                        fn m<T>(self) -> UWord
                    }
                    class C : I {
                        override fn m<^n>(self: ^n _) -> UWord = 0
                    }
                """.trimIndent())
                    .shouldFind<OverrideTypeParametersMismatchDiagnostic>()
            }

            "none, for a mutability parameter" {
                validateModule("""
                    class Box {
                        var n: S32 = 0
                    }
                    interface I {
                        fn m<^m>(self: ^m _) -> ^m Box
                    }
                    class C : I {
                        override fn m(self) -> own Box = Box()
                    }
                """.trimIndent()) should haveNoDiagnostics()
            }
        }
    }
})