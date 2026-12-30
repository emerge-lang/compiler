package compiler.compiler.binding

import compiler.compiler.negative.useValidModule
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrPackage
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

/**
 * What the backend is told about declarations, so that it doesn't have to look at the code of other modules.
 */
class DeclarationIrTest : FreeSpec({
    fun irOf(code: String): IrPackage = useValidModule(code.trimIndent()).toBackendIr()
        .modules.single { it.name.toString() == "testmodule" }
        .packages.single()

    fun IrPackage.function(name: String): IrFunction = functions.single { it.canonicalName.simpleName == name }.overloads.single()

    "implementation of functions" {
        val ir = irOf("""
            fn emergeFn() {}
            intrinsic fn intrinsicFn()
            external(C) nothrow fn externalFn()
            interface I {
                fn abstractFn(self)
            }
            class C : I {
                override fn abstractFn(self) {}
            }
        """)
        ir.function("emergeFn").implementation shouldBe IrFunction.Implementation.EMERGE
        ir.function("intrinsicFn").implementation shouldBe IrFunction.Implementation.INTRINSIC
        ir.function("externalFn").implementation shouldBe IrFunction.Implementation.EXTERNAL_C
        ir.function("externalFn").isExternalC shouldBe true
        ir.interfaces.single().memberFunctions.flatMap { it.overloads }.single { it.canonicalName.simpleName == "abstractFn" }
            .implementation shouldBe IrFunction.Implementation.ABSTRACT
        ir.classes.single().memberFunctions.flatMap { it.overloads }.single { it.canonicalName.simpleName == "abstractFn" }
            .implementation shouldBe IrFunction.Implementation.EMERGE
    }

    "global variables that need code to be initialized" {
        irOf("""
            NUMBER: S32 = 3
            BOOL: Bool = true
            NOTHING: S32? = null
            BOXED: S32? = 3
            TEXT: String = "foo"
            CALL: S32 = foo()
            fn foo() -> S32 = 3
        """)
            .variables
            .associate { it.name.simpleName to it.needsCodeToInitialize } shouldBe mapOf(
                "NUMBER" to false,
                "BOOL" to false,
                "NOTHING" to true,
                "BOXED" to true,
                "TEXT" to true,
                "CALL" to true,
            )
    }

    "exported functions come before others, in the order of their declaration" {
        irOf("""
            interface A : NonToken {}
            export interface B : NonToken {}
            private fn foo(p: A) -> S32 = 1
            export fn foo(p: B & S32) -> S32 = 2
            fn foo(p: String) -> S32 = 3
            export fn foo(p: Bool) -> S32 = 4
        """)
            .functions.single { it.canonicalName.simpleName == "foo" }
            .overloads
            .map { it.declaredAt.lineNumber.toInt() }
            .let { lines -> lines.map { it - lines.min() } } shouldBe listOf(1, 3, 0, 2)
    }

    "fields of member variables and type parameters come before those of mixins" {
        val clazz = irOf("""
            interface I {
                fn foo(self)
            }
            class Trait : I {
                override fn foo(self) {}
            }
            class C<T> : I {
                x: S32 = init
                nothrow constructor {
                    mixin Trait()
                }
            }
        """).classes.single { it.canonicalName.simpleName == "C" }

        // the code that uses the mixin is what allocates its field; make that happen as early as possible
        clazz.memberFunctions.flatMap { it.overloads }.forEach { it.body }
        clazz.constructor.body

        clazz.fields.size shouldBe 3
        val memberVariable = clazz.memberVariables.single()
        val fieldId = (memberVariable.readStrategy as IrClass.MemberVariable.AccessStrategy.BareField).fieldId
        clazz.fields.map { it.id } shouldBe listOf(0, 1, 2)
        fieldId shouldBe 0
        clazz.typeParameterFields.values.single().id shouldBe 1
        (clazz.fields.last().type as IrSimpleType).baseType.canonicalName.simpleName shouldBe "Trait"
    }
})
