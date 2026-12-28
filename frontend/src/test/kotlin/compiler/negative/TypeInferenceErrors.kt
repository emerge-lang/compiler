package compiler.compiler.negative

import compiler.diagnostic.Diagnostic
import compiler.diagnostic.ExplicitInferTypeWithArgumentsDiagnostic
import compiler.diagnostic.IntegerLiteralOutOfRangeDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.TypeDeductionErrorDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe

class TypeInferenceErrors : FreeSpec({
    "cyclic inference in functions" {
        validateModule("""
            fn a() = b()
            fn b() = a()
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>(allowMultiple = true)
    }

    "cyclic inference in a function that invokes itself" {
        validateModule("""
            fn a() = a()
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>(allowMultiple = true)
    }

    "cyclic inference through the receiver of an invocation" {
        validateModule("""
            fn a() = a().plus(1)
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>(allowMultiple = true)
    }

    "cyclic inference through the argument of an invocation" {
        validateModule("""
            fn f(p: S32) -> S32 = p
            fn a() = f(b())
            fn b() = a()
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>(allowMultiple = true)
    }

    "cyclic inference in variables and functions (mixed)" {
        validateModule("""
            x = y
            y = a()
            fn a() = z
            z = x
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>()
    }

    "cannot infer for variable without initializer expression" {
        validateModule("""
            fn foo() {
                x: _
            }
        """.trimIndent())
            .shouldFind<TypeDeductionErrorDiagnostic>()
    }

    "explicit inference type cannot have parameters" {
        validateModule("""
            class S<T> {}
            fn foo() {
                x: _<S32> = S()
            }
        """.trimIndent())
            .shouldFind<ExplicitInferTypeWithArgumentsDiagnostic>()
    }

    "bounds of type variables" - {
        val declarations = """
            interface A {}
            interface B : A {}
            interface C : A {}
            interface E {}
            class Box<T> {
                var value: T = init
            }
            fn pick<X>(a: X, b: X) -> X {
                return a
            }
            fn takeOne<X>(a: Box<in X>) {}
            fn takeTwo<X>(a: Box<in X>, b: Box<in X>) {}
        """.trimIndent()

        "the closest common supertype of an in-variant and an out-variant type argument" - {
            "is out read Any?" {
                validateModule(declarations + "\n" + """
                    fn f(p: Box<in B>, q: Box<out C>) -> Box<out read Any?> {
                        return pick(p, q)
                    }
                """.trimIndent())
                    .shouldHaveNoDiagnostics()
            }

            "reads as nothing closer than read Any?" {
                validateModule(declarations + "\n" + """
                    fn f(p: Box<in B>, q: Box<out C>) -> A {
                        return pick(p, q).value
                    }
                """.trimIndent())
                    .shouldFind<ReturnTypeMismatchDiagnostic>()
            }
        }

        "the closest common supertype of a type parameter and Nothing of any mutability is the type parameter, as Nothing is const" {
            validateModule(declarations + "\n" + """
                fn f<T : const A>(t: T, n: mut Nothing) -> T {
                    return pick(t, n)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "an intersection as the upper bound" {
            validateModule(declarations + "\n" + """
                fn f(a: Box<in A & E>) {
                    takeOne(a)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "an intersection and a nullable type as upper bounds" {
            validateModule(declarations + "\n" + """
                fn f(a: Box<in A & E>, b: Box<in C?>) {
                    takeTwo(a, b)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }

    "type arguments and the types of numeric literals" - {
        val declarations = """
            import emerge.std.collections.ArrayList
            import emerge.std.collections.HashMap

            class Bag<T> {}
            class Box<T> {
                var value: T = init
            }
            interface Super<T> {}
            class Sub<T> : Super<T> {}
            class Holder {
                var bag: Bag<Bag<String>> = Bag()
            }
            fn pick<X>(a: X, b: X) -> X = a
            fn takeStrings(a: Bag<String>) {}
            fn takeBagAnd<X>(a: Bag<X>, b: X) {}
            fn takeArray<X>(a: Array<X>) {}
            fn overloaded(a: S32, b: S64) {}
            fn overloaded(a: UWord, b: U8) {}
        """.trimIndent()

        fun valid(code: String) = validateModule(declarations + "\n" + code.trimIndent()).shouldHaveNoDiagnostics()

        "from the expected type of a call" - {
            listOf(
                "x: Bag<String> = Bag()",
                "x: Bag<Bag<String>> = Bag()",
                "x: Bag<Bag<String>>? = Bag()",
                "x: ArrayList<ArrayList<String>> = ArrayList()",
                "var x: ArrayList<ArrayList<String>> = ArrayList()\nset x = ArrayList()",
                "x: Super<Bag<String>> = Sub()",
                "x: Bag<out Any> = Bag()",
                "x: Box<Any> = Box(\"a\")",
                "x: Box<Bag<String>> = Box(Bag())",
                "x: Bag<Bag<String>> = if (p) Bag() else Bag()",
                "x: Array<Bag<String>?> = Array.new(5, null)",
                "set h.bag = Bag()",
                "takeStrings(Bag())",
            ).forEach { code ->
                code {
                    valid("fn test(p: Bool, h: mut Holder) {\n$code\n}")
                }
            }
        }

        "from the receiver" - {
            "for a call" {
                valid("""
                    fn test(l: mut ArrayList<ArrayList<String>>) {
                        l.append(ArrayList())
                    }
                """)
            }

            "for a numeric literal" {
                valid("""
                    fn test(m: mut HashMap<U32, String>, l: mut ArrayList<U8>, s: UWord, t: S64) {
                        a: UWord = s.coerceAtLeast(3)
                        b: S64 = t.coerceAtLeast(-3)
                        c: String? = m[7]
                        set m[7] = "a"
                        l.append(3)
                    }
                """)
            }
        }

        "for a numeric literal" - {
            "from the other arguments, regardless of the order" {
                valid("""
                    fn test(s: UWord, b: Bag<U8>) {
                        x: UWord = pick(s, 3)
                        y: UWord = pick(3, s)
                        takeBagAnd(b, 3)
                    }
                """)
            }

            "from the expected type of the call" {
                valid("""
                    fn test() {
                        x: UWord = pick(3, 4)
                        y: Box<UWord> = Box(3)
                    }
                """)
            }

            "from the expected type of the call, with an F-bound" {
                valid("""
                    fn max<T : Comparable<T>>(a: T, b: T) -> T = if (a < b) b else a
                    fn test() {
                        x: UWord = max(3, 4)
                    }
                """)
            }

            "from the overload that fits the other arguments" {
                valid("""
                    fn test(s: UWord) {
                        overloaded(s, 3)
                    }
                """)
            }

            "stays S32 if there is nothing to infer from" {
                valid("""
                    fn test() {
                        x: S32 = pick(3, 4)
                    }
                """)
            }

            "out of the range of the inferred type" {
                validateModule(declarations + "\n" + """
                    fn test(b: U8) {
                        x = pick(b, 300)
                    }
                """.trimIndent())
                    .shouldFind<IntegerLiteralOutOfRangeDiagnostic>()
            }
        }

        "a type parameter of the called function is not expected of an argument" {
            valid("""
                fn test() {
                    takeArray([1, 2])
                }
            """)
        }

        "an expected type that cannot be met leaves the inference as it is" {
            validateModule(declarations + "\n" + """
                fn test() {
                    x: Box<S32> = Box("a")
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "const String"
                    it.targetType.toString() shouldBe "const S32"
                }
        }
    }

    "a variable an argument doesn't fit leads to no further errors" - {
        val box = """
            class Box {
                var v: S32 = 0
            }
        """.trimIndent()

        "for an own T" {
            val (_, diagnostics) = validateModule("""
                $box
                fn repeat<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)
                fn test(shared: mut Box) {
                    boxes: own Array<mut Box> = repeat(shared)
                }
            """.trimIndent())
            diagnostics.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldHaveSize(1)
            diagnostics.shouldFind<ValueNotAssignableDiagnostic> {
                it.sourceType.toString() shouldBe "mut testmodule.Box"
            }
        }

        "for a type argument" {
            val (_, diagnostics) = validateModule("""
                $box
                class Holder<T> {
                    value: T = init
                }
                fn unwrap<T>(h: read Holder<T>) -> read T = h.value
                fn test() {
                    x: read Box = unwrap("not a holder")
                }
            """.trimIndent())
            diagnostics.filter { it.severity >= Diagnostic.Severity.ERROR }.shouldHaveSize(1)
        }
    }

    "explicit type arguments give the arguments their expected types" - {
        "a numeric literal" {
            validateModule("""
                fn id<T>(v: T) -> T = v
                fn test() {
                    x: S8 = id::<S8>(1)
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }

        "the numeric literals in an array literal" {
            validateModule("""
                fn repeat<T>(capture v: own T) -> own Array<T> = Array.new::<T>(3, v)
                fn test() {
                    a: own Array<Array<S8>> = repeat::<Array<S8>>([1, 2])
                }
            """.trimIndent())
                .shouldHaveNoDiagnostics()
        }
    }
})
