package compiler.compiler.negative

import compiler.diagnostic.NotIsolatedArgumentDiagnostic
import compiler.diagnostic.ReturnTypeMismatchDiagnostic
import compiler.diagnostic.ValueNotAssignableDiagnostic
import compiler.diagnostic.ValueNotIsolatedDiagnostic
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe

class OwnershipTests : FreeSpec({
    val box = """
        class Box {
            var value: S32 = 0
        }
    """.trimIndent()

    "type arguments" - {
        "ref elements are not owned ones" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> read Array<mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "owned elements are not ref ones" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> read Array<ref mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "ref elements can be read as owned ones, which promises less" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> read Array<out mut Box> = a
            """.trimIndent()) should haveNoDiagnostics()
        }

        "owned elements cannot be read as ref ones" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> read Array<out ref mut Box> = a
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "for const elements, the ownership makes no difference" {
            validateModule("""
                $box
                fn f(a: read Array<const Box>) -> read Array<ref const Box> = a
                fn g(a: read Array<ref const Box>) -> read Array<const Box> = a
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type parameter takes the ownership of what it is bound to" {
            validateModule("""
                $box
                class Holder<T> {
                    items: Array<T> = init
                }
                fn f(h: read Holder<ref mut Box>) -> read Array<ref mut Box> = h.items
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a type parameter of a function is inferred from ref elements" {
            validateModule("""
                $box
                fn size<T>(a: read Array<T>) -> UWord = a.size
                fn f(a: read Array<ref mut Box>) -> UWord = size(a)
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an error message names the ownership" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) {
                    b: read Array<mut Box> = a
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic>()
        }
    }

    "reading" - {
        val holders = """
            $box
            class Holder {
                owned: mut Box = init
                ref referred: mut Box = init
            }
        """.trimIndent()

        "an owned member through a read holder is read" {
            validateModule("""
                $holders
                fn f(h: read Holder) -> mut Box = h.owned
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "an owned member through a const holder is const" {
            validateModule("""
                $holders
                fn f(h: const Holder) -> const Box = h.owned
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a ref member keeps its mutability" {
            validateModule("""
                $holders
                fn f(h: read Holder) -> mut Box = h.referred
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an owned element through a read array is read" {
            validateModule("""
                $box
                fn f(a: read Array<mut Box>) -> mut Box = a[0]
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic>()
        }

        "an owned element through a const array is const" {
            validateModule("""
                $box
                fn f(a: const Array<mut Box>) -> const Box = a[0]
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a ref element keeps its mutability" {
            validateModule("""
                $box
                fn f(a: read Array<ref mut Box>) -> mut Box = a[0]
            """.trimIndent()) should haveNoDiagnostics()
        }

        "an element of a type parameter through a read holder is no value of the parameter" {
            validateModule("""
                class Holder<T> {
                    value: T = init
                    fn peek(self) -> T = self.value
                }
            """.trimIndent())
                .shouldFind<ReturnTypeMismatchDiagnostic> {
                    it.message shouldBe "Type mismatch: read T cannot be proven to be a subtype of T"
                }
        }

        "the type of a value of a type parameter read through a read reference shows the mutability" {
            validateModule("""
                class Holder<T> {
                    value: T = init
                }
                fn f<T>(h: read Holder<T>) {
                    x: T = h.value
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "read T"
                    it.targetType.toString() shouldBe "T"
                }
        }

        "a getter with a mutability parameter gives the element as read through the receiver" {
            validateModule("""
                $box
                class Holder<T> {
                    value: T = init
                    fn peek<^m>(self: ^m _) -> ^m T = self.value
                }
                fn f(m: mut Holder<mut Box>, c: const Holder<mut Box>) {
                    x: mut Box = m.peek()
                    y: const Box = c.peek()
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "iterating a collection gives the elements as read through it" {
            validateModule("""
                $box
                fn f(m: mut Array<mut Box>, r: read Array<mut Box>) {
                    mr: mut _ = m.asRange()
                    x: mut Box = mr.front()
                    rr: mut _ = r.asRange()
                    y: mut Box = rr.front()
                }
            """.trimIndent())
                .shouldFind<ValueNotAssignableDiagnostic> {
                    it.sourceType.toString() shouldBe "read testmodule.Box"
                }
        }
    }

    "isolation is needed only for owned slots" - {
        val holders = """
            $box
            class Owning {
                var box: mut Box = init
            }
            class Referring {
                ref var box: mut Box = init
            }
            class Holder<T> {
                var value: T = init
                fn put(self: mut _, v: T) {
                    set self.value = v
                }
            }
        """.trimIndent()

        "constructing with a shared value for an owned member" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    o: const Owning = Owning(shared)
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic>()
        }

        "constructing with a shared value for a ref member" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    r: const Referring = Referring(shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "constructing with a shared value for a type parameter bound to a ref one" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    h: own Holder<ref mut Box> = Holder::<ref mut Box>(shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "constructing with a shared value for a type parameter bound to an owned one" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    o: own Holder<mut Box> = Holder(shared)
                }
            """.trimIndent())
                .shouldFind<NotIsolatedArgumentDiagnostic>()
        }

        "storing a shared value into a ref member of an own object" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    r: own Referring = Referring(Box())
                    set r.box = shared
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "storing a shared value into an owned member of an own object" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    o: own Owning = Owning(Box())
                    set o.box = shared
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic>()
        }

        "passing a shared value along with an own object, for a ref slot" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    r: own Holder<ref mut Box> = Holder::<ref mut Box>(Box())
                    r.put(shared)
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "passing a shared value along with an own object, for an owned slot" {
            validateModule("""
                $holders
                fn test(shared: mut Box) {
                    o: own Holder<mut Box> = Holder(Box())
                    o.put(shared)
                }
            """.trimIndent())
                .shouldFind<ValueNotIsolatedDiagnostic>()
        }

        "an array literal of shared values for ref elements" {
            validateModule("""
                $box
                fn test(shared: mut Box) {
                    a: own Array<ref mut Box> = [shared]
                }
            """.trimIndent()) should haveNoDiagnostics()
        }

        "a referred object can be captured out of an own object" {
            validateModule("""
                $holders
                fn test() -> mut Box {
                    r: own Referring = Referring(Box())
                    keep: mut Box = r.box
                    frozen: const Referring = r
                    return keep
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }

    "member variables" - {
        "can be declared ref" {
            validateModule("""
                $box
                class Holder {
                    ref box: mut Box = init
                }
            """.trimIndent()) should haveNoDiagnostics()
        }
    }
})
