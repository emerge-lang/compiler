package io.github.tmarsteel.emerge.backend.llvm.intrinsics

import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmPointerType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib.instructionAliasAttributes

internal val identityCopy = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>>(
    "emerge.platform.identityCopy",
    PointerToAnyEmergeValue,
) {
    instructionAliasAttributes()

    val self by param(PointerToAnyEmergeValue)
    @Suppress("UNUSED")
    val selfType by param(PointerToAnyEmergeValue)

    body {
        self.afterReferenceCreated(false)
        ret(self)
    }
}

internal val stringCopy = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmPointerType<out EmergeHeapAllocated>>(
    "emerge.core.String::copy",
    PointerToAnyEmergeValue,
) {
    instructionAliasAttributes()

    val self by param(PointerToAnyEmergeValue)

    body {
        self.afterReferenceCreated(false)
        ret(self)
    }
}