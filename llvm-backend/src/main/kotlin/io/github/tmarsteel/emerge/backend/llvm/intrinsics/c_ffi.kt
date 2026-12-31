package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAttribute
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType.Companion.pointerTo
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmVoidType
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmThreadLocalMode
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmVisibility

/** Implementation of `emerge.ffi.c.cPointerAt`. */
internal val cPointerAt = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<LlvmVoidType>>(
    "emerge.ffi.c.cPointerAt",
    pointerTo(LlvmVoidType),
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)
    functionAttribute(LlvmFunctionAttribute.NoFree)

    val pointers by param(pointerTo(LlvmVoidType))
    val elementIndex by param(EmergeUWordType)

    body {
        val elementPointer = getelementptr(
            pointers.reinterpretAs(pointerTo(pointerTo(LlvmVoidType))),
            elementIndex,
        ).get()
        ret(elementPointer.dereference())
    }
}

/** Implementation of `emerge.linux.libc.currentEnvironment`: loads libc's current `char** environ`. */
internal val currentEnvironment = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<LlvmVoidType>>(
    "emerge.linux.libc.currentEnvironment",
    pointerTo(LlvmVoidType),
) {
    functionAttribute(LlvmFunctionAttribute.NoUnwind)
    functionAttribute(LlvmFunctionAttribute.WillReturn)
    functionAttribute(LlvmFunctionAttribute.NoRecurse)

    body {
        val environ = context.declareGlobal(
            pointerTo(pointerTo(LlvmVoidType)),
            LlvmThreadLocalMode.NOT_THREAD_LOCAL,
            "environ",
            LlvmVisibility.DEFAULT,
        )
        ret(environ.dereference().reinterpretAs(pointerTo(LlvmVoidType)))
    }
}
