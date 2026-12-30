package io.github.tmarsteel.emerge.backend.llvm

import io.github.tmarsteel.emerge.backend.api.IntrinsicsNotImplementedException
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrInterface
import io.github.tmarsteel.emerge.backend.api.ir.IrMemberFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrSourceFile
import io.github.tmarsteel.emerge.backend.api.ir.IrSourceLocation
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.isIntrinsicWithoutImplementation
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.string.shouldContain
import io.mockk.every
import io.mockk.mockk
import java.nio.file.Paths

class UnimplementedIntrinsicsTest : FreeSpec({
    val testPackage = CanonicalElementName.Package(listOf("test"))
    val someClass = mockk<IrClass> { every { canonicalName } returns CanonicalElementName.BaseType(testPackage, "C") }
    val someInterface = mockk<IrInterface> { every { canonicalName } returns CanonicalElementName.BaseType(testPackage, "I") }
    val arrayClass = mockk<IrClass> { every { canonicalName } returns EmergeConstants.CoreModule.ARRAY_TYPE_NAME }

    fun toplevel(hasBody: Boolean = false, isExternalC: Boolean = false) = mockk<IrFunction> {
        every { canonicalName } returns CanonicalElementName.Function(testPackage, "magic")
        every { implementation } returns when {
            hasBody -> IrFunction.Implementation.EMERGE
            isExternalC -> IrFunction.Implementation.EXTERNAL_C
            else -> IrFunction.Implementation.INTRINSIC
        }
    }

    fun member(owner: IrBaseType, name: String, isStatic: Boolean, nParameters: Int) = mockk<IrMemberFunction> {
        every { canonicalName } returns CanonicalElementName.Function(owner.canonicalName, name)
        every { ownerBaseType } returns owner
        every { implementation } returns if (owner is IrInterface && !isStatic) IrFunction.Implementation.ABSTRACT else IrFunction.Implementation.INTRINSIC
        every { declaresReceiver } returns !isStatic
        every { supportsDynamicDispatch } returns !isStatic
        every { parameters } returns List(nParameters) { mockk() }
    }

    "functions that need an implementation" {
        toplevel().isIntrinsicWithoutImplementation shouldBe true
        member(someClass, "magic", isStatic = false, 1).isIntrinsicWithoutImplementation shouldBe true
        member(someClass, "magic", isStatic = true, 0).isIntrinsicWithoutImplementation shouldBe true
        member(someInterface, "magic", isStatic = true, 0).isIntrinsicWithoutImplementation shouldBe true
    }

    "functions that don't need an implementation" {
        toplevel(hasBody = true).isIntrinsicWithoutImplementation shouldBe false
        toplevel(isExternalC = true).isIntrinsicWithoutImplementation shouldBe false
        // abstract
        member(someInterface, "magic", isStatic = false, 1).isIntrinsicWithoutImplementation shouldBe false
    }

    "only the array functions that are replaced on invocation are exempt" {
        member(arrayClass, "new", isStatic = true, 2).isIntrinsicWithoutImplementation shouldBe false
        member(arrayClass, "empty", isStatic = true, 0).isIntrinsicWithoutImplementation shouldBe false

        member(arrayClass, "new", isStatic = true, 3).isIntrinsicWithoutImplementation shouldBe true
        member(arrayClass, "magic", isStatic = true, 0).isIntrinsicWithoutImplementation shouldBe true
        member(someClass, "new", isStatic = true, 2).isIntrinsicWithoutImplementation shouldBe true
    }

    "the message names the target, the function and its location" {
        val function = toplevel()
        every { function.declaredAt } returns object : IrSourceLocation {
            override val file = object : IrSourceFile {
                override val path = Paths.get("files.em")
            }
            override val lineNumber = 46u
            override val columnNumber = 1u
        }

        val message = IntrinsicsNotImplementedException("some-target", listOf(function)).message!!
        message shouldContain "some-target"
        message shouldContain "test.magic (files.em:46)"
    }
})
