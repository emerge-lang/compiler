package compiler.compiler.negative

import compiler.ast.AstFunctionAttribute
import compiler.ast.type.NamedTypeReference
import compiler.binding.AccessorKind
import compiler.diagnostic.AccessorContractViolationDiagnostic
import compiler.diagnostic.AmbiguousInvocationDiagnostic
import compiler.diagnostic.AmbiguousMemberVariableAccessDiagnostic
import compiler.diagnostic.ConflictingFunctionAttributesDiagnostic
import compiler.diagnostic.ElementNotAccessibleDiagnostic
import compiler.diagnostic.FunctionMissingAttributeDiagnostic
import compiler.diagnostic.GetterAndSetterHaveDifferentTypesDiagnostics
import compiler.diagnostic.IllegalAssignmentDiagnostic
import compiler.diagnostic.MissingCallArguments
import compiler.diagnostic.MultipleAccessorsForVirtualMemberVariableDiagnostic
import compiler.diagnostic.NotAllMemberVariablesInitializedDiagnostic
import compiler.diagnostic.OverrideAccessorDeclarationMismatchDiagnostic
import compiler.diagnostic.SuperfluousSafeObjectTraversal
import compiler.diagnostic.UnresolvedMemberVariableDiagnostic
import compiler.diagnostic.UnsafeObjectTraversalDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.VirtualAndActualMemberVariableNameClashDiagnostic
import compiler.lexer.Keyword
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.inspectors.forOne
import io.kotest.matchers.collections.haveSize
import io.kotest.matchers.nulls.shouldNotBeNull
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.beInstanceOf
import io.kotest.matchers.types.shouldBeInstanceOf

class VirtualMemberVariableErrors : FreeSpec({
    "marking a method both get and set produces a conflict" {
        validateModule("""
            class A {
                get set fn bla(self) -> S32 = 0
            }
        """.trimIndent())
            .shouldFind<ConflictingFunctionAttributesDiagnostic> {
                it.attributes should haveSize(2)
                it.attributes.forOne {
                    it.attributeName.keyword shouldBe Keyword.GET
                }
                it.attributes.forOne {
                    it.attributeName.keyword shouldBe Keyword.SET
                }
            }
    }

    "physical and virtual clash" - {
        "with getter only " {
            validateModule("""
                class A {
                    var n: S32 = 0
                    
                    get fn n(self) = 1
                }
            """.trimIndent())
                .shouldFind<VirtualAndActualMemberVariableNameClashDiagnostic> {
                    it.memberVar.name.value shouldBe "n"
                }
        }

        "with setter only " {
            validateModule("""
                class A {
                    var n: S32 = 0
                    
                    set fn n(self, value: S32) {}
                }
            """.trimIndent())
                .shouldFind<VirtualAndActualMemberVariableNameClashDiagnostic> {
                    it.memberVar.name.value shouldBe "n"
                }
        }

        "with getter and setter " {
            validateModule("""
                class A {
                    var n: S32 = 0
                    
                    get fn n(self) = 1
                    set fn n(self, value: S32) {}
                }
            """.trimIndent())
                .shouldFind<VirtualAndActualMemberVariableNameClashDiagnostic> {
                    it.memberVar.name.value shouldBe "n"
                }
        }
    }

    "mismatch with super fn" - {
        "super not declared accessor, override is" - {
            "override as get" {
                validateModule("""
                    interface I  {
                        fn bla(self) -> S32
                    }
                    class A : I {
                        override get fn bla(self) -> S32 = 0
                    }
                """.trimIndent())
                    .shouldFind<OverrideAccessorDeclarationMismatchDiagnostic>()
            }

            "override as set" {
                validateModule("""
                    interface I  {
                        fn bla(self, v: S32)
                    }
                    class A : I {
                        override set fn bla(self: mut _, v: S32) {}
                    }
                """.trimIndent())
                    .shouldFind<OverrideAccessorDeclarationMismatchDiagnostic>()
            }
        }

        "super declared accessor, override not" - {
            "super as get" {
                validateModule("""
                    interface I  {
                        get fn bla(self) -> S32
                    }
                    class A : I {
                        override fn bla(self) -> S32 = 0
                    }
                """.trimIndent())
                    .shouldFind<OverrideAccessorDeclarationMismatchDiagnostic>()
            }

            "override as set" {
                validateModule("""
                    interface I  {
                        get fn bla(self) -> S32
                    }
                    class A : I {
                        override fn bla(self) -> S32 {}
                    }
                """.trimIndent())
                    .shouldFind<OverrideAccessorDeclarationMismatchDiagnostic>()
            }
        }
    }

    "contract verification" - {
        "getters" - {
            "must take a single self argument" - {
                "no arguments" {
                    validateModule("""
                        interface I {
                            get fn bla() -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }
                "two arguments" {
                    validateModule("""
                        interface I {
                            get fn bla(self, foo: S32) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }
            }

            "self argument must be readonly" - {
                "explicitly declared mut" {
                    validateModule("""
                        interface I {
                            get fn bla(self: mut _) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "explicitly declared const" {
                    validateModule("""
                        interface I {
                            get fn bla(self: const _) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "explicitly declared own" {
                    validateModule("""
                        interface I {
                            get fn bla(self: own _) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "mutable through generic bound" {
                    validateModule("""
                        interface I {
                            get fn bla<S : mut Any>(self: S) -> S32
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "explicitly declared const on a class that isn't const" {
                    validateModule("""
                        class C {
                            get fn bla(self: const _) -> S32 = 1
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }
            }

            "on a const class, self is const, and usable through any reference" - {
                "declared const by itself" {
                    validateModule("""
                        class C : const Any {
                            x: S32 = init
                            get fn doubled(self) -> S32 = self.x * 2
                            get fn tripled(self: read _) -> S32 = self.x * 3
                        }
                        fn useRead(c: read C) -> S32 = c.doubled + c.tripled
                        fn useConst(c: const C) -> S32 = c.doubled
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }

                "const through a supertype" {
                    validateModule("""
                        interface Frozen : const Any {}
                        class C : Frozen {
                            x: S32 = init
                            get fn doubled(self) -> S32 = self.x * 2
                        }
                        fn use(c: read C) -> S32 = c.doubled
                    """.trimIndent())
                        .shouldHaveNoDiagnostics()
                }
            }

            "self argument must be borrowed" {
                validateModule("""
                    interface I {
                        get fn bla(capture self) -> S32
                    }
                """.trimIndent())
                    .shouldFind<AccessorContractViolationDiagnostic> {
                        it.accessor.name.value shouldBe "bla"
                    }
            }
        }
        "setters" - {
            "must take two arguments, the first being a receiver" - {
                "no arguments" {
                    validateModule("""
                        interface I {
                            set fn bla()
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "one argument, receiver" {
                    validateModule("""
                        interface I {
                            set fn bla(self: mut _)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "one argument, not receiver" {
                    validateModule("""
                        class A {}
                        interface I {
                            set fn bla(other: mut A)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "two arguments, no receiver" {
                    validateModule("""
                        class A {}
                        interface I {
                            set fn bla(other: mut A, value: S32)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "three arguments with receiver" {
                    validateModule("""
                        interface I {
                            set fn bla(self: mut _, value1: S32, value2: S32)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }
            }

            "self argument must be borrowed" {
                validateModule("""
                    interface I {
                        set fn bla(capture self: mut _, v: S32)
                    }
                """.trimIndent())
                    .shouldFind<AccessorContractViolationDiagnostic> {
                        it.accessor.name.value shouldBe "bla"
                    }
            }

            "self argument must be mutable" - {
                "explicitly declared const" {
                    validateModule("""
                        interface I {
                            set fn bla(self: const _, v: S32)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "explicitly declared read" {
                    validateModule("""
                        interface I {
                            set fn bla(self: read _, v: S32)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }

                "explicitly declared own" {
                    validateModule("""
                        interface I {
                            set fn bla(self: own _, v: S32)
                        }
                    """.trimIndent())
                        .shouldFind<AccessorContractViolationDiagnostic> {
                            it.accessor.name.value shouldBe "bla"
                        }
                }
            }

            "must return Unit" {
                validateModule("""
                    interface I {
                        set fn bla(self: mut _, v: S32) -> Bool
                    }
                """.trimIndent())
                    .shouldFind<AccessorContractViolationDiagnostic> {
                        it.accessor.name.value shouldBe "bla"
                    }
            }
        }
    }

    "across multiple accessors" - {
        // getters can't collide as members of a base type because they'll form an overload-set and then clash
        // with each other, resulting in a diagnostic pointing that out. So no need to produce a second diagnostic
        // that is just noisy
        // getters on package level cannot collide, because they'll also form an overload set. If the overloads
        // are ambiguous, that results in a diagnostic. Same thing as on basetype level. If they are unambiguous,
        // that is fine. It must be okay, so one can define a getter on two distinct types that happen to have the same name

        // collisions across multiple packages are handled by the ambiguity-handling of invocationexpression

        "two setters in the same base type" {
            validateModule("""
                interface I {
                    set fn bla(self: mut _, value: S32)
                    set fn bla(self: mut _, value: UWord)
                }
            """.trimIndent())
                .shouldFind<MultipleAccessorsForVirtualMemberVariableDiagnostic> {
                    it.memberVarName shouldBe "bla"
                    it.kind shouldBe AccessorKind.Write
                }
        }

        "two setters in the same package" {
            validateModule("""
                interface I {}
                
                set fn bla(self: mut I, value: S32) {}
                set fn bla(self: mut I, value: UWord) {}
            """.trimIndent())
                .shouldFind<MultipleAccessorsForVirtualMemberVariableDiagnostic> {
                    it.memberVarName shouldBe "bla"
                    it.kind shouldBe AccessorKind.Write
                }
        }

        "getter and setter have different type" - {
            "on base type level" {
                validateModule("""
                    interface I {
                        get fn bla(self) -> S32
                        set fn bla(self: mut _, value: UWord)
                    }
                """.trimIndent())
                    .shouldFind<GetterAndSetterHaveDifferentTypesDiagnostics> {
                        it.getter.name.value shouldBe "bla"
                        it.setter.name.value shouldBe "bla"
                    }
            }

            "on package level" {
                validateModule("""
                    interface I {}
                    interface Decoy {}
                    
                    get fn bla(self: I) -> S32 = 0
                    set fn bla(self: mut I, value: UWord) {}
                    set fn bla(self: mut Decoy, value: SWord) {} // this should be ignored because Decoy and I are disjoint
                """.trimIndent())
                    .shouldFind<GetterAndSetterHaveDifferentTypesDiagnostics> {
                        it.getter.name.value shouldBe "bla"
                        it.setter.name.value shouldBe "bla"
                        it.setter.parameters.parameters.firstOrNull().shouldNotBeNull().type.shouldNotBeNull().shouldBeInstanceOf<NamedTypeReference>().simpleName shouldBe "I"
                    }
            }
        }
    }

    "use-site ambiguity" - {
        "between multiple package-level getters" {
            validateModule("""
                // defining X and Y as disjoint types helps declare two identically-named getters in the same packag
                interface X {}
                interface Y {}
                class C : X & Y {}
                get fn p(self: X) -> Bool = false
                get fn p(self: Y) -> Bool = true
                fn test() {
                    l = C().p
                }
            """.trimIndent())
                .shouldFind< AmbiguousMemberVariableAccessDiagnostic> {
                    it.memberVariableName shouldBe "p"
                }
        }

        "between multiple package-level setters" {
            validateModule("""
                interface X {}
                interface Y {}
                class C : X & Y {}
                set fn m(self: mut X, value: S32) {}
                set fn m(self: mut Y, value: String) {}
                fn test() {
                    var l = C()
                    set l.m = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousMemberVariableAccessDiagnostic>() {
                    it.memberVariableName shouldBe "m"
                }
        }

        "between package-level getter and actual member variable" {
            validateModule("""
                class C {
                    p: Bool = false
                }
                get fn p(self: C) -> Bool = true
                fn test() {
                    l = C().p
                }
            """.trimIndent())
                .shouldFind< AmbiguousMemberVariableAccessDiagnostic> {
                    it.memberVariableName shouldBe "p"
                }
        }

        "between package-level setter and actual member variable" {
            validateModule("""
                class C {
                    var p: S32 = 0
                }
                set fn p(self: mut C, value: String) {}
                fn test() {
                    var l = C()
                    set l.p = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousMemberVariableAccessDiagnostic>() {
                    it.memberVariableName shouldBe "p"
                }
        }

        "between package-level getter and member-fn-getter" {
            validateModule("""
                class C {
                    get fn p(self: mut _) -> Bool = false
                }
                get fn p(self: C) -> Bool = true
                fn test() {
                    l = C().p
                }
            """.trimIndent())
                .shouldFind<AmbiguousMemberVariableAccessDiagnostic> {
                    it.memberVariableName shouldBe "p"
                }
        }

        "between package-level setter and member-fn-setter" {
            validateModule("""
                class C {
                    set fn p(self: mut _, v: Bool) {}
                }
                set fn p(self: mut C, v: S32) {}
                fn test() {
                    var l = C()
                    set l.p = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousMemberVariableAccessDiagnostic> {
                    it.memberVariableName shouldBe "p"
                }
        }
    }

    "missing function attribute" - {
        "on package level getter" {
            validateModule("""
                interface I {}
                fn foo(self: I) -> S32 = 0
                fn test(p: I) = p.foo
            """.trimIndent())
                .shouldFind<FunctionMissingAttributeDiagnostic> {
                    it.function.name shouldBe "foo"
                    it.attribute should beInstanceOf<AstFunctionAttribute.Accessor>()
                    (it.attribute as AstFunctionAttribute.Accessor).kind shouldBe AccessorKind.Read
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "on member getter" {
            validateModule("""
                interface I {
                    fn foo(self) -> S32
                }
                fn test(p: I) = p.foo
            """.trimIndent())
                .shouldFind<FunctionMissingAttributeDiagnostic> {
                    it.function.name shouldBe "foo"
                    it.attribute should beInstanceOf<AstFunctionAttribute.Accessor>()
                    (it.attribute as AstFunctionAttribute.Accessor).kind shouldBe AccessorKind.Read
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "on package level setter" {
            validateModule("""
                interface I {}
                fn foo(self: I, v: S32) {}
                fn test(p: mut I) {
                    set p.foo = 3
                }
            """.trimIndent())
                .shouldFind<FunctionMissingAttributeDiagnostic> {
                    it.function.name shouldBe "foo"
                    it.attribute should beInstanceOf<AstFunctionAttribute.Accessor>()
                    (it.attribute as AstFunctionAttribute.Accessor).kind shouldBe AccessorKind.Write
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "on member setter" {
            validateModule("""
                interface I {
                    fn foo(self, v: S32)
                }
                fn test(p: mut I) {
                    set p.foo = 3
                }
            """.trimIndent())
                .shouldFind<FunctionMissingAttributeDiagnostic> {
                    it.function.name shouldBe "foo"
                    it.attribute should beInstanceOf<AstFunctionAttribute.Accessor>()
                    (it.attribute as AstFunctionAttribute.Accessor).kind shouldBe AccessorKind.Write
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }
    }

    "accessors require a fully initialized object" - {
        "member getter" {
            validateModule("""
                class Test {
                    n: S32
                
                    get fn foo(self) -> Bool = false
                
                    constructor {
                        localBool = self.foo
                        set self.n = 3
                    }
                }
            """.trimIndent())
                .shouldFind<NotAllMemberVariablesInitializedDiagnostic>()
        }

        "member setter" {
            validateModule("""
                class Test {
                    n: S32
                
                    set fn foo(self: mut _, v: Bool) {}
                
                    constructor {
                        set self.foo = false
                        set self.n = 3
                    }
                }
            """.trimIndent())
                .shouldFind<NotAllMemberVariablesInitializedDiagnostic>()
        }
    }

    "assignment to a getter-only property" - {
        "member getter" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                }
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic> {
                    it.message shouldBe "Member variable p is read-only"
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "computed receiver with member getter" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                }
                fn make() -> C = C()
                fn test() {
                    set make().p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic> {
                    it.message shouldBe "Member variable p is read-only"
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "computed receiver without a member" {
            validateModule("""
                class C {}
                fn make() -> C = C()
                fn test() {
                    set make().p = 3
                }
            """.trimIndent())
                .shouldFind<UnresolvedMemberVariableDiagnostic> {
                    it.accessExpression.memberName.value shouldBe "p"
                }
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "package getter" {
            validateModule("""
                class C {}
                get fn p(self: C) -> S32 = 1
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic> {
                    it.message shouldBe "Member variable p is read-only"
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "unrelated extension with the same name" {
            validateModule("""
                class C {}
                class Other {}
                get fn p(self: Other) -> S32 = 1
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<UnresolvedMemberVariableDiagnostic> {
                    it.accessExpression.memberName.value shouldBe "p"
                }
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "ambiguous package getters" {
            validateModule("""
                interface X {}
                interface Y {}
                class C : X & Y {}
                get fn p(self: X) -> S32 = 1
                get fn p(self: Y) -> S32 = 2
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousInvocationDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "ambiguous member getters" {
            validateModule("""
                interface X {
                    get fn p(self) -> S32
                }
                interface Y {
                    get fn p(self) -> S32
                }
                class C : X & Y {}
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousInvocationDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "ambiguous member and package getter" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                }
                get fn p(self: C) -> S32 = 2
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<AmbiguousInvocationDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "nullable receiver with plain access" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                }
                fn test(c: mut C?) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<UnsafeObjectTraversalDiagnostic>()
                .shouldFind<IllegalAssignmentDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "nullable receiver with safe access" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                }
                fn test(c: mut C?) {
                    set c?.p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic>()
                .shouldNotFind<UnsafeObjectTraversalDiagnostic>()
                .shouldNotFind<SuperfluousSafeObjectTraversal>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "getter with invalid arity" {
            validateModule("""
                class C {
                    get fn p(self, first: S32, second: S32) -> S32 = 1
                }
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<AccessorContractViolationDiagnostic>()
                .shouldFind<MissingCallArguments>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "getter and setter" {
            validateModule("""
                class C {
                    get fn p(self) -> S32 = 1
                    set fn p(self: mut _, value: S32) {}
                }
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "generic package getter" {
            validateModule("""
                class Box<T> {}
                get fn p<T>(self: Box<T>) -> S32 = 0
                fn test(box: mut Box<S32>) {
                    set box.p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "getter with unsatisfiable generic constraints" {
            validateModule("""
                interface Marker {}
                class Box<T> {}
                class NotMarker {}
                get fn p<T : Marker>(self: Box<T>) -> S32 = 0
                fn test(box: mut Box<NotMarker>) {
                    set box.p = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.reason shouldBe "NotMarker is not a subtype of Marker"
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "getter with an unsatisfiable direct receiver constraint" {
            validateModule("""
                interface Marker {}
                class NotMarker {}
                get fn p<T : Marker>(self: T) -> S32 = 0
                fn test(value: mut NotMarker) {
                    set value.p = 3
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.reason shouldBe "NotMarker is not a subtype of Marker"
                }
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
                .shouldNotFind<IllegalAssignmentDiagnostic>()
        }

        "inherited member getter" {
            validateModule("""
                interface I {
                    get fn p(self) -> S32
                }
                class C : I {
                    override get fn p(self) -> S32 = 1
                }
                fn test(c: mut C) {
                    set c.p = 3
                }
            """.trimIndent())
                .shouldFind<IllegalAssignmentDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }

        "inaccessible member getter" {
            val dependency = CanonicalElementName.Package(listOf("module_A"))
            validateModules(
                IntegrationTestModule.of("module_A", """
                    package module_A
                    export class C {
                        module get fn p(self) -> S32 = 1
                    }
                """.trimIndent()),
                IntegrationTestModule.of("module_B", """
                    package module_B
                    import module_A.C
                    fn test(c: mut C) {
                        set c.p = 3
                    }
                """.trimIndent(), uses = setOf(dependency)),
            )
                .shouldFind<IllegalAssignmentDiagnostic>()
                .shouldFind<ElementNotAccessibleDiagnostic>()
                .shouldNotFind<UnresolvedMemberVariableDiagnostic>()
        }
    }

    "unresolvable" - {
        "getter" {
            validateModule("""
                class C {}
                fn test() {
                    var l = C().p
                }
            """.trimIndent())
                .shouldFind<UnresolvedMemberVariableDiagnostic> {
                    it.accessExpression.memberName.value shouldBe "p"
                }
        }

        "setter" {
            validateModule("""
                class C {}
                fn test() {
                    var l = C()
                    set l.p = 3
                }
            """.trimIndent())
                .shouldFind<UnresolvedMemberVariableDiagnostic> {
                    it.accessExpression.memberName.value shouldBe "p"
                }
        }
    }
})