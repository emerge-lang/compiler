package io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib

import io.github.tmarsteel.emerge.backend.llvm.codegen.emergeStringLiteral
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmBooleanType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFixedIntegerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFunctionAttribute
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmInlineStructType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmIntegerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmIntrinsic
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS16Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS64Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmS8Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU16Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU64Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmU8Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmValue
import io.github.tmarsteel.emerge.backend.llvm.dsl.SignedMin
import io.github.tmarsteel.emerge.backend.llvm.dsl.s16
import io.github.tmarsteel.emerge.backend.llvm.dsl.s32
import io.github.tmarsteel.emerge.backend.llvm.dsl.s64
import io.github.tmarsteel.emerge.backend.llvm.dsl.s8
import io.github.tmarsteel.emerge.backend.llvm.dsl.u8
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeFallibleCallResult.Companion.fallibleSuccess
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeLlvmContext
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeSWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.EmergeUWordType
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.inlineThrow
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.sWord
import io.github.tmarsteel.emerge.backend.llvm.intrinsics.uWord
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import java.math.BigInteger

internal val intrinsicNumberOperations: List<KotlinLlvmFunction<EmergeLlvmContext, out LlvmType>> by lazy {
    listOf(
        unaryMinus_s8,
        unaryMinus_s16,
        unaryMinus_s32,
        unaryMinus_s64,
        unaryMinus_sWord,
        bitwiseNot_s8,
        bitwiseNot_u8,
        bitwiseNot_s16,
        bitwiseNot_u16,
        bitwiseNot_s32,
        bitwiseNot_u32,
        bitwiseNot_s64,
        bitwiseNot_u64,
        bitwiseNot_sWord,
        bitwiseNot_uWord,
        bitwiseNot_bool,
        plus_s8,
        plus_u8,
        plus_s16,
        plus_u16,
        plus_s32,
        plus_u32,
        plus_s64,
        plus_u64,
        plus_sWord,
        plus_uWord,
        minus_s8,
        minus_u8,
        minus_s16,
        minus_u16,
        minus_s32,
        minus_u32,
        minus_s64,
        minus_u64,
        minus_sWord,
        minus_uWord,
        times_s8,
        times_u8,
        times_s16,
        times_u16,
        times_s32,
        times_u32,
        times_s64,
        times_u64,
        times_sWord,
        times_uWord,
        divideBy_s8,
        divideBy_u8,
        divideBy_s16,
        divideBy_u16,
        divideBy_s32,
        divideBy_u32,
        divideBy_s64,
        divideBy_u64,
        divideBy_sWord,
        divideBy_uWord,
        remainder_s8,
        remainder_u8,
        remainder_s16,
        remainder_u16,
        remainder_s32,
        remainder_u32,
        remainder_s64,
        remainder_u64,
        remainder_sWord,
        remainder_uWord,
        shiftLeft_u8,
        shiftLeft_s8,
        shiftLeft_u16,
        shiftLeft_s16,
        shiftLeft_u32,
        shiftLeft_s32,
        shiftLeft_u64,
        shiftLeft_s64,
        shiftLeft_uWord,
        shiftLeft_sWord,
        logicalShiftRight_u8,
        logicalShiftRight_s8,
        logicalShiftRight_u16,
        logicalShiftRight_s16,
        logicalShiftRight_u32,
        logicalShiftRight_s32,
        logicalShiftRight_u64,
        logicalShiftRight_s64,
        logicalShiftRight_uWord,
        logicalShiftRight_sWord,
        arithmeticShiftRight_s8,
        arithmeticShiftRight_s16,
        arithmeticShiftRight_s32,
        arithmeticShiftRight_s64,
        arithmeticShiftRight_sWord,
        compareTo_s8,
        compareTo_u8,
        compareTo_s16,
        compareTo_u16,
        compareTo_s32,
        compareTo_u32,
        compareTo_s64,
        compareTo_u64,
        compareTo_sWord,
        compareTo_uWord,
        equals_s8,
        equals_u8,
        equals_s16,
        equals_u16,
        equals_s32,
        equals_u32,
        equals_s64,
        equals_u64,
        equals_sWord,
        equals_uWord,
        equals_bool,
        convert_s8_to_s16,
        convert_s8_to_s32,
        convert_s8_to_s64,
        convert_s8_to_sWord,
        convert_s16_to_s32,
        convert_s16_to_s64,
        convert_s16_to_sWord,
        convert_s32_to_s64,
        convert_s32_to_sWord,
        convert_u8_to_u16,
        convert_u8_to_u32,
        convert_u8_to_u64,
        convert_u8_to_uWord,
        convert_u16_to_u32,
        convert_u16_to_u64,
        convert_u16_to_uWord,
        convert_u32_to_u64,
        convert_u32_to_uWord,
        convert_s64_to_sWord_lossy,
        convert_u64_to_uWord_lossy,
        convert_uWord_to_u64_lossy,
        convert_uWord_to_u32_lossy,
        convert_u32_to_u8_lossy,
        convert_u32_to_u16_lossy,
        convert_uWord_to_s64_lossy,
        convert_sWord_to_u64_lossy,
        convert_sWord_to_s64_lossy,
        reinterpret_s8_as_u8,
        reinterpret_u8_as_s8,
        reinterpret_s16_as_u16,
        reinterpret_u16_as_s16,
        reinterpret_s32_as_u32,
        reinterpret_u32_as_s32,
        reinterpret_s64_as_u64,
        reinterpret_u64_as_s64,
        reinterpret_sWord_as_uWord,
        reinterpret_uWord_as_sWord,
        bitwise_and_s8,
        bitwise_and_u8,
        bitwise_and_s16,
        bitwise_and_u16,
        bitwise_and_s32,
        bitwise_and_u32,
        bitwise_and_s64,
        bitwise_and_u64,
        bitwise_and_sWord,
        bitwise_and_uWord,
        bitwise_or_s8,
        bitwise_or_u8,
        bitwise_or_s16,
        bitwise_or_u16,
        bitwise_or_s32,
        bitwise_or_u32,
        bitwise_or_s64,
        bitwise_or_u64,
        bitwise_or_sWord,
        bitwise_or_uWord,
        bitwise_xor_s8,
        bitwise_xor_u8,
        bitwise_xor_s16,
        bitwise_xor_u16,
        bitwise_xor_s32,
        bitwise_xor_u32,
        bitwise_xor_s64,
        bitwise_xor_u64,
        bitwise_xor_sWord,
        bitwise_xor_uWord,
        binary_and_bool,
        binary_or_bool,
        binary_xor_bool,
        copy_s8,
        copy_u8,
        copy_s16,
        copy_u16,
        copy_s32,
        copy_u32,
        copy_s64,
        copy_u64,
        copy_sWord,
        copy_uWord,
        copy_bool,
        uword_max,
        sword_max,
        sword_min,
    )
}

private fun <T : LlvmIntegerType> buildUnaryMinusFn(
    emergeTypeSimpleName: String,
    llvmType: T,
    constantFactory: EmergeLlvmContext.(Long) -> LlvmValue<T>,
) : KotlinLlvmFunction<EmergeLlvmContext, T> {
    return KotlinLlvmFunction.define(
        "emerge.core.${emergeTypeSimpleName}::unaryMinus",
        llvmType,
    ) {
        instructionAliasAttributes()

        val self by param(llvmType)

        body {
            ret(sub(context.constantFactory(0), self))
        }
    }
}

private val unaryMinus_s8 = buildUnaryMinusFn("S8", LlvmS8Type) { s8(it.toByte()) }
private val unaryMinus_s16 = buildUnaryMinusFn("S16", LlvmS16Type) { s16(it.toShort()) }
private val unaryMinus_s32 = buildUnaryMinusFn("S32", LlvmS32Type) { s32(it.toInt()) }
private val unaryMinus_s64 = buildUnaryMinusFn("S64", LlvmS64Type) { s64(it) }
private val unaryMinus_sWord = buildUnaryMinusFn("SWord", EmergeSWordType) { sWord(it) }

private fun <T : LlvmIntegerType> buildBitwiseNotFn(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, T> {
    return KotlinLlvmFunction.define(
        "emerge.core.${emergeSignedTypeSimpleName}::bitwiseNot",
        llvmType,
    ) {
        instructionAliasAttributes()

        val self by param(llvmType)

        body {
            ret(not(self))
        }
    }
}

private val bitwiseNot_s8 = buildBitwiseNotFn("S8", LlvmS8Type)
private val bitwiseNot_u8 = buildBitwiseNotFn("U8", LlvmU8Type)
private val bitwiseNot_s16 = buildBitwiseNotFn("S16", LlvmS16Type)
private val bitwiseNot_u16 = buildBitwiseNotFn("U16", LlvmU16Type)
private val bitwiseNot_s32 = buildBitwiseNotFn("S32", LlvmS32Type)
private val bitwiseNot_u32 = buildBitwiseNotFn("U32", LlvmU32Type)
private val bitwiseNot_s64 = buildBitwiseNotFn("S64", LlvmS64Type)
private val bitwiseNot_u64 = buildBitwiseNotFn("U64", LlvmU64Type)
private val bitwiseNot_sWord = buildBitwiseNotFn("SWord", EmergeSWordType)
private val bitwiseNot_uWord = buildBitwiseNotFn("UWord", EmergeUWordType)
private val bitwiseNot_bool = buildBitwiseNotFn("Bool", LlvmBooleanType)

private fun <T : LlvmIntegerType> buildBinaryOpWithOverflow(
    emergeFunctionCanonicalName: String,
    llvmIntrinsicName: String,
    llvmType: T,
    messageOnOverflow: String,
): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    val llvmIntrinsic = LlvmIntrinsic(
        llvmIntrinsicName,
        listOf(llvmType),
        listOf(llvmType, llvmType),
        object : LlvmInlineStructType() {
            val result by structMember(llvmType)
            val hadOverflow by structMember(LlvmBooleanType)
        },
    )

    return KotlinLlvmFunction.define(
        emergeFunctionCanonicalName,
        EmergeFallibleCallResult.WithValue(llvmType),
    ) {
        functionAttribute(LlvmFunctionAttribute.NoFree)
        functionAttribute(LlvmFunctionAttribute.NoRecurse)
        functionAttribute(LlvmFunctionAttribute.WillReturn)
        functionAttribute(LlvmFunctionAttribute.AlwaysInline)

        val operand1 by param(llvmType)
        val operand2 by param(llvmType)

        body {
            val intrinsicResult = call(llvmIntrinsic, listOf(operand1, operand2))
            conditionalBranch(
                condition = extractValue(intrinsicResult) { hadOverflow },
                ifTrue = {
                    inlineThrow(context.arithmeticErrorClazz, listOf(
                        context.emergeStringLiteral(messageOnOverflow)
                    ))
                }
            )
            ret(fallibleSuccess(extractValue(intrinsicResult) { result }))
        }
    }
}

private fun <T : LlvmIntegerType> buildSignedAdditionWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::plus",
        "llvm.sadd.with.overflow.*",
        llvmType,
        "Signed integer addition overflow",
    )
}

private fun <T : LlvmIntegerType> buildUnsignedAdditionWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::plus",
        "llvm.uadd.with.overflow.*",
        llvmType,
        "Unsigned integer addition overflow",
    )
}

private val plus_s8 = buildSignedAdditionWithOverflow("S8", LlvmS8Type)
private val plus_u8 = buildUnsignedAdditionWithOverflow("U8", LlvmU8Type)
private val plus_s16 = buildSignedAdditionWithOverflow("S16", LlvmS16Type)
private val plus_u16 = buildUnsignedAdditionWithOverflow("U16", LlvmU16Type)
private val plus_s32 = buildSignedAdditionWithOverflow("S32", LlvmS32Type)
private val plus_u32 = buildUnsignedAdditionWithOverflow("U32", LlvmU32Type)
private val plus_s64 = buildSignedAdditionWithOverflow("S64", LlvmS64Type)
private val plus_u64 = buildUnsignedAdditionWithOverflow("U64", LlvmU64Type)
private val plus_sWord = buildSignedAdditionWithOverflow("SWord", EmergeSWordType)
private val plus_uWord = buildUnsignedAdditionWithOverflow("UWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildSignedSubtractionWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::minus",
        "llvm.ssub.with.overflow.*",
        llvmType,
        "Signed integer subtraction overflow",
    )
}

private fun <T : LlvmIntegerType> buildUnsignedSubtractionWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::minus",
        "llvm.usub.with.overflow.*",
        llvmType,
        "Unsigned integer subtraction overflow",
    )
}

private val minus_s8 = buildSignedSubtractionWithOverflow("S8", LlvmS8Type)
private val minus_u8 = buildUnsignedSubtractionWithOverflow("U8", LlvmU8Type)
private val minus_s16 = buildSignedSubtractionWithOverflow("S16", LlvmS16Type)
private val minus_u16 = buildUnsignedSubtractionWithOverflow("U16", LlvmU16Type)
private val minus_s32 = buildSignedSubtractionWithOverflow("S32", LlvmS32Type)
private val minus_u32 = buildUnsignedSubtractionWithOverflow("U32", LlvmU32Type)
private val minus_s64 = buildSignedSubtractionWithOverflow("S64", LlvmS64Type)
private val minus_u64 = buildUnsignedSubtractionWithOverflow("U64", LlvmU64Type)
private val minus_sWord = buildSignedSubtractionWithOverflow("SWord", EmergeSWordType)
private val minus_uWord = buildUnsignedSubtractionWithOverflow("UWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildSignedMultiplicationWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::times",
        "llvm.smul.with.overflow.*",
        llvmType,
        "Signed integer multiplication overflow",
    )
}

private fun <T : LlvmIntegerType> buildUnsignedMultiplicationWithOverflow(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return buildBinaryOpWithOverflow(
        "emerge.core.${emergeSignedTypeSimpleName}::times",
        "llvm.umul.with.overflow.*",
        llvmType,
        "Unsigned integer multiplication overflow",
    )
}

private val times_s8 = buildSignedMultiplicationWithOverflow("S8", LlvmS8Type)
private val times_u8 = buildUnsignedMultiplicationWithOverflow("U8", LlvmU8Type)
private val times_s16 = buildSignedMultiplicationWithOverflow("S16", LlvmS16Type)
private val times_u16 = buildUnsignedMultiplicationWithOverflow("U16", LlvmU16Type)
private val times_s32 = buildSignedMultiplicationWithOverflow("S32", LlvmS32Type)
private val times_u32 = buildUnsignedMultiplicationWithOverflow("U32", LlvmU32Type)
private val times_s64 = buildSignedMultiplicationWithOverflow("S64", LlvmS64Type)
private val times_u64 = buildUnsignedMultiplicationWithOverflow("U64", LlvmU64Type)
private val times_sWord = buildSignedMultiplicationWithOverflow("SWord", EmergeSWordType)
private val times_uWord = buildUnsignedMultiplicationWithOverflow("UWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildSignedDivisionWithZeroCheck(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return KotlinLlvmFunction.define(
        "emerge.core.${emergeSignedTypeSimpleName}::divideBy",
        EmergeFallibleCallResult.WithValue(llvmType),
    ) {
        instructionAliasAttributes()

        val operand1 by param(llvmType)
        val operand2 by param(llvmType)

        body {
            conditionalBranch(
                condition = isZero(operand2),
                ifTrue = {
                    inlineThrow(context.arithmeticErrorClazz, listOf(
                        context.emergeStringLiteral("division by zero")
                    ))
                }
            )

            ret(fallibleSuccess(sdiv(operand1, operand2)))
        }
    }
}

private fun <T : LlvmIntegerType> buildUnsignedDivisionWithZeroCheck(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<T>> {
    return KotlinLlvmFunction.define(
        "emerge.core.${emergeSignedTypeSimpleName}::divideBy",
        EmergeFallibleCallResult.WithValue(llvmType),
    ) {
        instructionAliasAttributes()

        val operand1 by param(llvmType)
        val operand2 by param(llvmType)

        body {
            conditionalBranch(
                condition = isZero(operand2),
                ifTrue = {
                    inlineThrow(context.arithmeticErrorClazz, listOf(
                        context.emergeStringLiteral("division by zero")
                    ))
                }
            )

            ret(fallibleSuccess(udiv(operand1, operand2)))
        }
    }
}

private val divideBy_s8 = buildSignedDivisionWithZeroCheck("S8", LlvmS8Type)
private val divideBy_u8 = buildUnsignedDivisionWithZeroCheck("U8", LlvmU8Type)
private val divideBy_s16 = buildSignedDivisionWithZeroCheck("S16", LlvmS16Type)
private val divideBy_u16 = buildUnsignedDivisionWithZeroCheck("U16", LlvmU16Type)
private val divideBy_s32 = buildSignedDivisionWithZeroCheck("S32", LlvmS32Type)
private val divideBy_u32 = buildUnsignedDivisionWithZeroCheck("U32", LlvmU32Type)
private val divideBy_s64 = buildSignedDivisionWithZeroCheck("S64", LlvmS64Type)
private val divideBy_u64 = buildUnsignedDivisionWithZeroCheck("U64", LlvmU64Type)
private val divideBy_sWord = buildSignedDivisionWithZeroCheck("SWord", EmergeSWordType)
private val divideBy_uWord = buildUnsignedDivisionWithZeroCheck("UWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildSignedCompareFn(
    emergeSignedTypeSimpleName: String,
    llvmType: T,
) : KotlinLlvmFunction<EmergeLlvmContext, T> {
    assert(llvmType.isSigned)

    val llvmSaturateSubIntrinsic = LlvmIntrinsic<T>(
        "llvm.ssub.sat.*",
        listOf(llvmType),
        listOf(llvmType, llvmType),
        llvmType,
    )

    return KotlinLlvmFunction.define(
        "emerge.core.${emergeSignedTypeSimpleName}::compareTo",
        llvmType,
    ) {
        instructionAliasAttributes()

        val lhs by param(llvmType)
        val rhs by param(llvmType)

        body {
            ret(
                call(llvmSaturateSubIntrinsic, listOf(lhs, rhs))
            )
        }
    }
}

private fun <R : LlvmIntegerType> buildUnsignedCompareFn(
    emergeUnsignedTypeSimpleName: String,
    subjectLlvmType: LlvmIntegerType,
    signedReturnType: R,
    constantFactory: EmergeLlvmContext.(Long) -> LlvmValue<R>,
) : KotlinLlvmFunction<EmergeLlvmContext, R> {
    assert(!subjectLlvmType.isSigned)
    assert(signedReturnType.isSigned)

    return KotlinLlvmFunction.define(
        "emerge.core.${emergeUnsignedTypeSimpleName}::compareTo",
        signedReturnType,
    ) {
        instructionAliasAttributes()

        val lhs by param(subjectLlvmType)
        val rhs by param(subjectLlvmType)

        body {
            assert(signedReturnType.getNBitsInContext(context) == subjectLlvmType.getNBitsInContext(context))

            conditionalBranch(
                condition = icmp(lhs, LlvmIntPredicate.EQUAL, rhs),
                ifTrue = {
                    ret(context.constantFactory(0))
                }
            )
            conditionalBranch(
                condition = icmp(lhs, LlvmIntPredicate.UNSIGNED_GREATER_THAN, rhs),
                ifTrue = {
                    ret(context.constantFactory(1))
                }
            )
            ret(context.constantFactory(-1))
        }
    }
}

private val compareTo_s8 = buildSignedCompareFn("S8", LlvmS8Type)
private val compareTo_u8 = buildUnsignedCompareFn("U8", LlvmU8Type, LlvmS8Type) { s8(it.toByte()) }
private val compareTo_s16 = buildSignedCompareFn("S16", LlvmS16Type)
private val compareTo_u16 = buildUnsignedCompareFn("U16", LlvmU16Type, LlvmS16Type) { s16(it.toShort()) }
private val compareTo_s32 = buildSignedCompareFn("S32", LlvmS32Type)
private val compareTo_u32 = buildUnsignedCompareFn("U32", LlvmU32Type, LlvmS32Type) { s32(it.toInt()) }
private val compareTo_s64 = buildSignedCompareFn("S64", LlvmS64Type)
private val compareTo_u64 = buildUnsignedCompareFn("U64", LlvmU64Type, LlvmS64Type) { s64(it) }
private val compareTo_sWord = buildSignedCompareFn("SWord", EmergeSWordType)
private val compareTo_uWord = buildUnsignedCompareFn("UWord", EmergeUWordType, EmergeSWordType) { sWord(it) }

private fun buildEqualsFn(emergeTypeSimpleName: String, llvmType: LlvmIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmBooleanType>(
    "emerge.core.${emergeTypeSimpleName}::equals",
    LlvmBooleanType,
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val other by param(llvmType)

    body {
        ret(icmp(self, LlvmIntPredicate.EQUAL, other))
    }
}

private val equals_s8 = buildEqualsFn("S8", LlvmS8Type)
private val equals_u8 = buildEqualsFn("U8", LlvmU8Type)
private val equals_s16 = buildEqualsFn("S16", LlvmS16Type)
private val equals_u16 = buildEqualsFn("U16", LlvmU16Type)
private val equals_s32 = buildEqualsFn("S32", LlvmS32Type)
private val equals_u32 = buildEqualsFn("U32", LlvmU32Type)
private val equals_s64 = buildEqualsFn("S64", LlvmS64Type)
private val equals_u64 = buildEqualsFn("U64", LlvmU64Type)
private val equals_sWord = buildEqualsFn("SWord", EmergeSWordType)
private val equals_uWord = buildEqualsFn("UWord", EmergeUWordType)
private val equals_bool = buildEqualsFn("Bool", LlvmBooleanType)

private fun <T : LlvmFixedIntegerType> buildSignedEnlargeFn(fromType: LlvmFixedIntegerType, toType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.S${fromType.nBits}::toS${toType.nBits}",
    toType,
) {
    assert(fromType.isSigned)
    assert(toType.isSigned)

    instructionAliasAttributes()

    val self by param(fromType)
    body {
        ret(enlargeSigned(self, toType))
    }
}

private fun buildSignedToWordFn(fromType: LlvmFixedIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeSWordType>(
    "emerge.core.S${fromType.nBits}::toSWord",
    EmergeSWordType,
) {
    assert(fromType.isSigned)

    instructionAliasAttributes()

    val self by param(fromType)
    body {
        ret(enlargeSigned(self, EmergeSWordType))
    }
}

private val convert_s8_to_s16 = buildSignedEnlargeFn(LlvmS8Type, LlvmS16Type)
private val convert_s8_to_s32 = buildSignedEnlargeFn(LlvmS8Type, LlvmS32Type)
private val convert_s8_to_s64 = buildSignedEnlargeFn(LlvmS8Type, LlvmS64Type)
private val convert_s8_to_sWord = buildSignedToWordFn(LlvmS8Type)
private val convert_s16_to_s32 = buildSignedEnlargeFn(LlvmS16Type, LlvmS32Type)
private val convert_s16_to_s64 = buildSignedEnlargeFn(LlvmS16Type, LlvmS64Type)
private val convert_s16_to_sWord = buildSignedToWordFn(LlvmS16Type)
private val convert_s32_to_s64 = buildSignedEnlargeFn(LlvmS32Type, LlvmS64Type)
private val convert_s32_to_sWord = buildSignedToWordFn(LlvmS32Type)

private fun <T : LlvmFixedIntegerType> buildUnsignedEnlargeFn(fromType: LlvmFixedIntegerType, toType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.U${fromType.nBits}::toU${toType.nBits}",
    toType,
) {
    assert(!fromType.isSigned)
    assert(!toType.isSigned)

    instructionAliasAttributes()

    val self by param(fromType)
    body {
        ret(enlargeUnsigned(self, toType))
    }
}

private fun buildUnsignedToWordFn(fromType: LlvmFixedIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.core.U${fromType.nBits}::toUWord",
    EmergeUWordType,
) {
    assert(!fromType.isSigned)

    instructionAliasAttributes()

    val self by param(fromType)
    body {
        ret(enlargeUnsigned(self, EmergeUWordType))
    }
}

private val convert_u8_to_u16 = buildUnsignedEnlargeFn(LlvmU8Type, LlvmU16Type)
private val convert_u8_to_u32 = buildUnsignedEnlargeFn(LlvmU8Type, LlvmU32Type)
private val convert_u8_to_u64 = buildUnsignedEnlargeFn(LlvmU8Type, LlvmU64Type)
private val convert_u8_to_uWord = buildUnsignedToWordFn(LlvmU8Type)
private val convert_u16_to_u32 = buildUnsignedEnlargeFn(LlvmU16Type, LlvmU32Type)
private val convert_u16_to_u64 = buildUnsignedEnlargeFn(LlvmU16Type, LlvmU64Type)
private val convert_u16_to_uWord = buildUnsignedToWordFn(LlvmU16Type)
private val convert_u32_to_u64 = buildUnsignedEnlargeFn(LlvmU32Type, LlvmU64Type)
private val convert_u32_to_uWord = buildUnsignedToWordFn(LlvmU32Type)

private fun <From : LlvmIntegerType, To : LlvmIntegerType> buildLossyConversionFn(
    fullSymbol: String,
    fromType: From,
    toType: To,
) = KotlinLlvmFunction.define<EmergeLlvmContext, To>(fullSymbol, toType) {
    val isSigned = fromType.isSigned
    assert(isSigned == toType.isSigned)

    instructionAliasAttributes()

    val fromValue by param(fromType)

    body {
        val fromNBits = fromType.getNBitsInContext(context)
        val toNBits = toType.getNBitsInContext(context)
        when {
            fromNBits == toNBits -> ret(fromValue.reinterpretAs(toType))
            toNBits > fromNBits -> if (isSigned) {
                ret(enlargeSigned(fromValue, toType))
            } else {
                ret(enlargeUnsigned(fromValue, toType))
            }
            else -> ret(truncate(fromValue, toType))
        }
    }
}

private val convert_s64_to_sWord_lossy = buildLossyConversionFn("emerge.core.S64::asSWord", LlvmS64Type, EmergeSWordType)
private val convert_u64_to_uWord_lossy = buildLossyConversionFn("emerge.core.U64::asUWord", LlvmU64Type, EmergeUWordType)
private val convert_uWord_to_u64_lossy = buildLossyConversionFn("emerge.core.UWord::asU64", EmergeUWordType, LlvmU64Type)
private val convert_uWord_to_u32_lossy = buildLossyConversionFn("emerge.core.UWord::asU32", EmergeUWordType, LlvmU32Type)
private val convert_u32_to_u8_lossy = buildLossyConversionFn("emerge.core.U32::asU8", LlvmU32Type, LlvmU8Type)
private val convert_u32_to_u16_lossy = buildLossyConversionFn("emerge.core.U32::asU16", LlvmU32Type, LlvmU16Type)
private val convert_uWord_to_s64_lossy = buildLossyConversionFn("emerge.core.UWord::asS64", EmergeUWordType, LlvmU64Type)
private val convert_sWord_to_u64_lossy = buildLossyConversionFn("emerge.core.SWord::asU64", EmergeSWordType, LlvmS64Type)
private val convert_sWord_to_s64_lossy = buildLossyConversionFn("emerge.core.SWord::asS64", EmergeSWordType, LlvmS64Type)

private fun <T : LlvmIntegerType> buildReinterpretFn(
    fullSymbol: String,
    fromType: T,
    toType: T,
) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(fullSymbol, toType) {
    instructionAliasAttributes()

    val self by param(fromType)

    body {
        assert(fromType.getNBitsInContext(context) == toType.getNBitsInContext(context))

        ret(self)
    }
}

private val reinterpret_s8_as_u8 = buildReinterpretFn("emerge.core.S8::asU8", LlvmS8Type, LlvmU8Type)
private val reinterpret_u8_as_s8 = buildReinterpretFn("emerge.core.U8::asS8", LlvmU8Type, LlvmS8Type)
private val reinterpret_s16_as_u16 = buildReinterpretFn("emerge.core.S16::asU16", LlvmS16Type, LlvmU16Type)
private val reinterpret_u16_as_s16 = buildReinterpretFn("emerge.core.U16::asS16", LlvmU16Type, LlvmS16Type)
private val reinterpret_s32_as_u32 = buildReinterpretFn("emerge.core.S32::asU32", LlvmS32Type, LlvmU32Type)
private val reinterpret_u32_as_s32 = buildReinterpretFn("emerge.core.U32::asS32", LlvmU32Type, LlvmS32Type)
private val reinterpret_s64_as_u64 = buildReinterpretFn("emerge.core.S64::asU64", LlvmS64Type, LlvmU64Type)
private val reinterpret_u64_as_s64 = buildReinterpretFn("emerge.core.U64::asS64", LlvmU64Type, LlvmS64Type)
private val reinterpret_sWord_as_uWord = buildReinterpretFn("emerge.core.SWord::asUWord", EmergeSWordType, EmergeUWordType)
private val reinterpret_uWord_as_sWord = buildReinterpretFn("emerge.core.UWord::asSWord", EmergeUWordType, EmergeSWordType)

private fun <T : LlvmIntegerType> buildSignedRemainderFn(
    llvmSignedTypeSimpleName: String,
    llvmType: T
) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.${llvmSignedTypeSimpleName}::rem",
    llvmType
) {
    assert(llvmType.isSigned)

    instructionAliasAttributes()

    val dividend by param(llvmType)
    val divisor by param(llvmType)

    body {
        ret(srem(dividend, divisor))
    }
}

private fun <T : LlvmIntegerType> buildUnsignedRemainderFn(
    llvmUnsignedTypeSimpleName: String,
    llvmType: T
) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.${llvmUnsignedTypeSimpleName}::rem",
    llvmType
) {
    assert(!llvmType.isSigned)

    instructionAliasAttributes()

    val dividend by param(llvmType)
    val divisor by param(llvmType)

    body {
        ret(urem(dividend, divisor))
    }
}

private val remainder_s8 = buildSignedRemainderFn("S8", LlvmS8Type)
private val remainder_u8 = buildUnsignedRemainderFn("U8", LlvmU8Type)
private val remainder_s16 = buildSignedRemainderFn("S16", LlvmS16Type)
private val remainder_u16 = buildUnsignedRemainderFn("U16", LlvmU16Type)
private val remainder_s32 = buildSignedRemainderFn("S32", LlvmS32Type)
private val remainder_u32 = buildUnsignedRemainderFn("U32", LlvmU32Type)
private val remainder_s64 = buildSignedRemainderFn("S64", LlvmS64Type)
private val remainder_u64 = buildUnsignedRemainderFn("U64", LlvmU64Type)
private val remainder_sWord = buildSignedRemainderFn("SWord", EmergeSWordType)
private val remainder_uWord = buildUnsignedRemainderFn("UWord", EmergeUWordType)

/**
 * shifting by more than there are bits in the type is undefined in LLVM and yields a poison value.
 */
private fun <T : LlvmIntegerType> BasicBlockBuilder<EmergeLlvmContext, *>.clampBitShiftAmount(givenAmount: LlvmValue<LlvmU8Type>, forType: T): LlvmValue<T> {
    val nBitsInType = forType.getNBitsInContext(context)
    check(nBitsInType <= UByte.MAX_VALUE.toUInt())
    val maxShiftAmount = enlargeUnsigned(context.u8(nBitsInType.toUByte()), forType)
    return call(SignedMin(forType), listOf(enlargeUnsigned(givenAmount, forType), maxShiftAmount))
}

private fun <T : LlvmIntegerType> buildShiftLeftFn(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.${typeSimpleName}::bitShiftLeft",
    llvmType,
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val amount by param(LlvmU8Type)

    body {
        ret(shl(self, clampBitShiftAmount(amount, llvmType)))
    }
}

private val shiftLeft_u8 = buildShiftLeftFn("U8", LlvmU8Type)
private val shiftLeft_s8 = buildShiftLeftFn("S8", LlvmS8Type)
private val shiftLeft_u16 = buildShiftLeftFn("U16", LlvmU16Type)
private val shiftLeft_s16 = buildShiftLeftFn("S16", LlvmS16Type)
private val shiftLeft_u32 = buildShiftLeftFn("U32", LlvmU32Type)
private val shiftLeft_s32 = buildShiftLeftFn("S32", LlvmS32Type)
private val shiftLeft_u64 = buildShiftLeftFn("U64", LlvmU64Type)
private val shiftLeft_s64 = buildShiftLeftFn("S64", LlvmS64Type)
private val shiftLeft_uWord = buildShiftLeftFn("UWord", EmergeSWordType)
private val shiftLeft_sWord = buildShiftLeftFn("SWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildLogicalBitShiftRightFn(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::logicalBitShiftRight",
    llvmType,
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val amount by param(LlvmU8Type)

    body {
        ret(lshr(self, clampBitShiftAmount(amount, llvmType)))
    }
}

private val logicalShiftRight_u8 = buildLogicalBitShiftRightFn("U8", LlvmU8Type)
private val logicalShiftRight_s8 = buildLogicalBitShiftRightFn("S8", LlvmS8Type)
private val logicalShiftRight_u16 = buildLogicalBitShiftRightFn("U16", LlvmU16Type)
private val logicalShiftRight_s16 = buildLogicalBitShiftRightFn("S16", LlvmS16Type)
private val logicalShiftRight_u32 = buildLogicalBitShiftRightFn("U32", LlvmU32Type)
private val logicalShiftRight_s32 = buildLogicalBitShiftRightFn("S32", LlvmS32Type)
private val logicalShiftRight_u64 = buildLogicalBitShiftRightFn("U64", LlvmU64Type)
private val logicalShiftRight_s64 = buildLogicalBitShiftRightFn("S64", LlvmS64Type)
private val logicalShiftRight_uWord = buildLogicalBitShiftRightFn("UWord", EmergeSWordType)
private val logicalShiftRight_sWord = buildLogicalBitShiftRightFn("SWord", EmergeUWordType)

private fun <T : LlvmIntegerType> buildArithmeticBitShiftRightFn(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::arithmeticBitShiftRight",
    llvmType,
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val amount by param(LlvmU8Type)

    body {
        ret(ashr(self, clampBitShiftAmount(amount, llvmType)))
    }
}

private val arithmeticShiftRight_s8 = buildArithmeticBitShiftRightFn("S8", LlvmS8Type)
private val arithmeticShiftRight_s16 = buildArithmeticBitShiftRightFn("S16", LlvmS16Type)
private val arithmeticShiftRight_s32 = buildArithmeticBitShiftRightFn("S32", LlvmS32Type)
private val arithmeticShiftRight_s64 = buildArithmeticBitShiftRightFn("S64", LlvmS64Type)
private val arithmeticShiftRight_sWord = buildArithmeticBitShiftRightFn("SWord", EmergeSWordType)

private fun <T : LlvmIntegerType> buildBitwiseAndFunction(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::bitwiseAnd",
    llvmType
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val other by param(llvmType)

    body {
        ret(and(self, other))
    }
}

private fun <T : LlvmIntegerType> buildBitwiseOrFunction(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::bitwiseOr",
    llvmType
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val other by param(llvmType)

    body {
        ret(or(self, other))
    }
}

private fun <T : LlvmIntegerType> buildBitwiseXorFunction(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::xor",
    llvmType
) {
    instructionAliasAttributes()

    val self by param(llvmType)
    val other by param(llvmType)

    body {
        ret(xor(self, other))
    }
}

private val bitwise_and_s8 = buildBitwiseAndFunction("S8", LlvmS8Type)
private val bitwise_and_u8 = buildBitwiseAndFunction("U8", LlvmU8Type)
private val bitwise_and_s16 = buildBitwiseAndFunction("S16", LlvmS16Type)
private val bitwise_and_u16 = buildBitwiseAndFunction("U16", LlvmU16Type)
private val bitwise_and_s32 = buildBitwiseAndFunction("S32", LlvmS32Type)
private val bitwise_and_u32 = buildBitwiseAndFunction("U32", LlvmU32Type)
private val bitwise_and_s64 = buildBitwiseAndFunction("S64", LlvmS64Type)
private val bitwise_and_u64 = buildBitwiseAndFunction("U64", LlvmU64Type)
private val bitwise_and_sWord = buildBitwiseAndFunction("SWord", EmergeSWordType)
private val bitwise_and_uWord = buildBitwiseAndFunction("UWord", EmergeUWordType)

private val bitwise_or_s8 = buildBitwiseOrFunction("S8", LlvmS8Type)
private val bitwise_or_u8 = buildBitwiseOrFunction("U8", LlvmU8Type)
private val bitwise_or_s16 = buildBitwiseOrFunction("S16", LlvmS16Type)
private val bitwise_or_u16 = buildBitwiseOrFunction("U16", LlvmU16Type)
private val bitwise_or_s32 = buildBitwiseOrFunction("S32", LlvmS32Type)
private val bitwise_or_u32 = buildBitwiseOrFunction("U32", LlvmU32Type)
private val bitwise_or_s64 = buildBitwiseOrFunction("S64", LlvmS64Type)
private val bitwise_or_u64 = buildBitwiseOrFunction("U64", LlvmU64Type)
private val bitwise_or_sWord = buildBitwiseOrFunction("SWord", EmergeSWordType)
private val bitwise_or_uWord = buildBitwiseOrFunction("UWord", EmergeUWordType)

private val bitwise_xor_s8 = buildBitwiseXorFunction("S8", LlvmS8Type)
private val bitwise_xor_u8 = buildBitwiseXorFunction("U8", LlvmU8Type)
private val bitwise_xor_s16 = buildBitwiseXorFunction("S16", LlvmS16Type)
private val bitwise_xor_u16 = buildBitwiseXorFunction("U16", LlvmU16Type)
private val bitwise_xor_s32 = buildBitwiseXorFunction("S32", LlvmS32Type)
private val bitwise_xor_u32 = buildBitwiseXorFunction("U32", LlvmU32Type)
private val bitwise_xor_s64 = buildBitwiseXorFunction("S64", LlvmS64Type)
private val bitwise_xor_u64 = buildBitwiseXorFunction("U64", LlvmU64Type)
private val bitwise_xor_sWord = buildBitwiseXorFunction("SWord", EmergeSWordType)
private val bitwise_xor_uWord = buildBitwiseXorFunction("UWord", EmergeUWordType)

private val binary_and_bool = buildBitwiseAndFunction("Bool", LlvmBooleanType)
private val binary_or_bool = buildBitwiseOrFunction("Bool", LlvmBooleanType)
private val binary_xor_bool = buildBitwiseXorFunction("Bool", LlvmBooleanType)

private fun <T : LlvmIntegerType> buildCopyFunction(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
    "emerge.core.$typeSimpleName::copy",
    llvmType,
) {
    instructionAliasAttributes()

    val self by param(llvmType)

    body {
        ret(self)
    }
}

private val copy_s8 = buildCopyFunction("S8", LlvmS8Type)
private val copy_u8 = buildCopyFunction("U8", LlvmU8Type)
private val copy_s16 = buildCopyFunction("S16", LlvmS16Type)
private val copy_u16 = buildCopyFunction("U16", LlvmU16Type)
private val copy_s32 = buildCopyFunction("S32", LlvmS32Type)
private val copy_u32 = buildCopyFunction("U32", LlvmU32Type)
private val copy_s64 = buildCopyFunction("S64", LlvmS64Type)
private val copy_u64 = buildCopyFunction("U64", LlvmU64Type)
private val copy_sWord = buildCopyFunction("SWord", EmergeSWordType)
private val copy_uWord = buildCopyFunction("UWord", EmergeUWordType)
private val copy_bool = buildCopyFunction("Bool", LlvmBooleanType)

private val uword_max = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeUWordType>(
    "emerge.core.UWord::max",
    EmergeUWordType,
) {
    instructionAliasAttributes()

    body {
        ret(context.uWord(EmergeUWordType.getMaxUnsignedValueInContext(context).ulongValueExact()))
    }
}

private val sword_min = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeSWordType>(
    "emerge.core.SWord::min",
    EmergeSWordType,
) {
    instructionAliasAttributes()

    body {
        ret(context.sWord(- nBitsSet(EmergeSWordType.getNBitsInContext(context) - 1u).toLong()))
    }
}

private val sword_max = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeSWordType>(
    "emerge.core.SWord::max",
    EmergeSWordType,
) {
    instructionAliasAttributes()

    body {
        ret(context.sWord((nBitsSet(EmergeSWordType.getNBitsInContext(context) - 1u) - 1u).toLong()))
    }
}

private fun BigInteger.ulongValueExact(): ULong {
    require(this <= ULong.MAX_VALUE.toBigInteger())
    return this.toLong().toULong()
}

private fun nBitsSet(nBits: UInt): ULong {
    require(nBits <= 64u)
    var value = 0uL
    var bitsRemaining = nBits
    while (bitsRemaining > 0u) {
        value = (value shl 1) or 1u
        bitsRemaining -= 1u
    }

    return value
}