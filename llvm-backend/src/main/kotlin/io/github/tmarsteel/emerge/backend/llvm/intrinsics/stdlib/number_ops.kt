package io.github.tmarsteel.emerge.backend.llvm.intrinsics.stdlib

import io.github.tmarsteel.emerge.backend.llvm.codegen.emergeStringLiteral
import io.github.tmarsteel.emerge.backend.llvm.dsl.BasicBlockBuilder
import io.github.tmarsteel.emerge.backend.llvm.dsl.KotlinLlvmFunction
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmBooleanType
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmConstant
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmFixedIntegerType
import io.github.tmarsteel.emerge.backend.llvm.dsl.floatConstant
import io.github.tmarsteel.emerge.backend.llvm.dsl.i1
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmF32Type
import io.github.tmarsteel.emerge.backend.llvm.dsl.LlvmF64Type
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
import io.github.tmarsteel.emerge.backend.llvm.jna.Llvm
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmIntPredicate
import io.github.tmarsteel.emerge.backend.llvm.jna.LlvmRealPredicate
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
        copy_f32,
        copy_f64,
        uword_max,
        sword_max,
        sword_min,
    ) + integerConversionFunctions + floatConversionFunctions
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

/**
 * LLVM folds comparing the result to 0 into a single `icmp` of the operands, for signed and for unsigned types.
 */
private fun buildCompareFn(emergeTypeSimpleName: String, llvmType: LlvmIntegerType): KotlinLlvmFunction<EmergeLlvmContext, LlvmS8Type> {
    val threeWayCompareIntrinsic = LlvmIntrinsic(
        if (llvmType.isSigned) "llvm.scmp.*" else "llvm.ucmp.*",
        listOf(LlvmS8Type, llvmType),
        listOf(llvmType, llvmType),
        LlvmS8Type,
    )

    return KotlinLlvmFunction.define(
        "emerge.core.${emergeTypeSimpleName}::compareTo",
        LlvmS8Type,
    ) {
        instructionAliasAttributes()

        val lhs by param(llvmType)
        val rhs by param(llvmType)

        body {
            ret(
                call(threeWayCompareIntrinsic, listOf(lhs, rhs))
            )
        }
    }
}

private val compareTo_s8 = buildCompareFn("S8", LlvmS8Type)
private val compareTo_u8 = buildCompareFn("U8", LlvmU8Type)
private val compareTo_s16 = buildCompareFn("S16", LlvmS16Type)
private val compareTo_u16 = buildCompareFn("U16", LlvmU16Type)
private val compareTo_s32 = buildCompareFn("S32", LlvmS32Type)
private val compareTo_u32 = buildCompareFn("U32", LlvmU32Type)
private val compareTo_s64 = buildCompareFn("S64", LlvmS64Type)
private val compareTo_u64 = buildCompareFn("U64", LlvmU64Type)
private val compareTo_sWord = buildCompareFn("SWord", EmergeSWordType)
private val compareTo_uWord = buildCompareFn("UWord", EmergeUWordType)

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

/**
 * One of the 10 emerge integer types, for generating the conversion functions between all of them.
 */
private class ConversionIntegerType(
    /** simple name of the emerge class, e.g. `S8` */
    val emergeName: String,
    val llvmType: LlvmIntegerType,
    /** `null` for SWord / UWord, whose width depends on the target */
    val nBits: UInt?,
) {
    val isSigned: Boolean get() = llvmType.isSigned

    /** the minimum value this type can hold if SWord / UWord are [wordNBits] bits wide */
    fun getMinValue(wordNBits: Int): BigInteger {
        val bits = (nBits ?: wordNBits.toUInt()).toInt()
        return if (isSigned) BigInteger.TWO.pow(bits - 1).negate() else BigInteger.ZERO
    }

    /** the maximum value this type can hold if SWord / UWord are [wordNBits] bits wide */
    fun getMaxValue(wordNBits: Int): BigInteger {
        val bits = (nBits ?: wordNBits.toUInt()).toInt()
        return BigInteger.TWO.pow(bits - if (isSigned) 1 else 0) - BigInteger.ONE
    }
}

private val conversionIntegerTypes = listOf(
    ConversionIntegerType("S8", LlvmS8Type, 8u),
    ConversionIntegerType("U8", LlvmU8Type, 8u),
    ConversionIntegerType("S16", LlvmS16Type, 16u),
    ConversionIntegerType("U16", LlvmU16Type, 16u),
    ConversionIntegerType("S32", LlvmS32Type, 32u),
    ConversionIntegerType("U32", LlvmU32Type, 32u),
    ConversionIntegerType("S64", LlvmS64Type, 64u),
    ConversionIntegerType("U64", LlvmU64Type, 64u),
    ConversionIntegerType("SWord", EmergeSWordType, null),
    ConversionIntegerType("UWord", EmergeUWordType, null),
)

/**
 * One of the 2 emerge float types, for generating the conversion functions to and from the integer types.
 */
private class ConversionFloatType(
    /** simple name of the emerge class, e.g. `F32` */
    val emergeName: String,
    val llvmType: LlvmType,
    /** bits in the mantissa, including the implicit one */
    val nMantissaBits: Int,
) {
    /** the largest / smallest finite value, as `Double`; exactly representable in this type */
    val maxValue: Double get() = if (llvmType === LlvmF32Type) Float.MAX_VALUE.toDouble() else Double.MAX_VALUE
    val minValue: Double get() = -maxValue
}

private val f32ConversionType = ConversionFloatType("F32", LlvmF32Type, 24)
private val f64ConversionType = ConversionFloatType("F64", LlvmF64Type, 53)
private val conversionFloatTypes = listOf(f32ConversionType, f64ConversionType)

/**
 * A conversion between integer types is lossless if every value of the source fits the target on every
 * Emerge target, i.e. with SWord / UWord 32 and 64 bits wide.
 */
private fun isLosslessIntegerConversion(from: ConversionIntegerType, to: ConversionIntegerType): Boolean {
    for (wordNBits in intArrayOf(32, 64)) {
        if (from.getMinValue(wordNBits) < to.getMinValue(wordNBits) || from.getMaxValue(wordNBits) > to.getMaxValue(wordNBits)) {
            return false
        }
    }

    return true
}

/**
 * An integer type converts to a float type losslessly if every value of the source is exactly
 * representable: the mantissa must cover the magnitude of every value, which limits the source to
 * 24 bits unsigned / 25 bits signed for F32 and 53 / 54 bits for F64.
 */
private fun isLosslessIntegerToFloatConversion(from: ConversionIntegerType, to: ConversionFloatType): Boolean {
    if (from.nBits == null) {
        // SWord / UWord are too wide on some targets
        return false
    }

    val maxNBits = if (from.isSigned) to.nMantissaBits + 1 else to.nMantissaBits
    return from.nBits.toInt() <= maxNBits
}

private fun <T : LlvmIntegerType> EmergeLlvmContext.integerConstant(type: T, value: BigInteger): LlvmValue<T> {
    val nBits = type.getNBitsInContext(this).toInt()
    check(value >= BigInteger.TWO.pow(nBits - 1).negate() && value < BigInteger.TWO.pow(nBits)) {
        "The value $value does not fit the $nBits-bit type $type"
    }

    // for values wider than 63 bits, the low 64 bits are still the correct representation
    return LlvmConstant(Llvm.LLVMConstInt(type.getRawInContext(this), value.toLong(), 0), type)
}

context(builder: KotlinLlvmFunction.DefinitionReceiver<*, *>)
private fun fallibleFunctionAttributes() {
    builder.functionAttribute(LlvmFunctionAttribute.AlwaysInline)
    builder.functionAttribute(LlvmFunctionAttribute.NoFree)
    builder.functionAttribute(LlvmFunctionAttribute.WillReturn)
    builder.functionAttribute(LlvmFunctionAttribute.NoRecurse)
}

/**
 * Fits [value] to the width of [to] and reads it with the sign of [to]: low bits kept when narrowing,
 * all bits kept at equal width, extended by the sign of the source type when widening.
 * This is what `toLossy` does, and what `as` returns when the value fits.
 */
private fun <From : LlvmIntegerType, To : LlvmIntegerType> BasicBlockBuilder<*, *>.convertIntegerLossy(
    value: LlvmValue<From>,
    to: To,
): LlvmValue<To> {
    val fromNBits = value.type.getNBitsInContext(context)
    val toNBits = to.getNBitsInContext(context)

    return when {
        fromNBits == toNBits -> value.reinterpretAs(to)
        toNBits > fromNBits -> if (value.type.isSigned) enlargeSigned(value, to) else enlargeUnsigned(value, to)
        else -> truncate(value, to)
    }
}

/** Like [convertIntegerLossy], but to a float type: rounds to the nearest representable value. */
private fun <From : LlvmIntegerType, F : LlvmType> BasicBlockBuilder<*, *>.convertIntegerToFloat(
    value: LlvmValue<From>,
    to: F,
): LlvmValue<F> {
    return if (value.type.isSigned) convertIntToFloatSigned(value, to) else convertIntToFloatUnsigned(value, to)
}

private fun buildIntegerToFn(from: ConversionIntegerType, to: ConversionIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmIntegerType>(
    "emerge.core.${from.emergeName}::to${to.emergeName}",
    to.llvmType,
) {
    instructionAliasAttributes()

    val self by param(from.llvmType)

    body {
        ret(convertIntegerLossy(self, to.llvmType))
    }
}

private fun buildIntegerToLossyFn(from: ConversionIntegerType, to: ConversionIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmIntegerType>(
    "emerge.core.${from.emergeName}::to${to.emergeName}Lossy",
    to.llvmType,
) {
    instructionAliasAttributes()

    val self by param(from.llvmType)

    body {
        ret(convertIntegerLossy(self, to.llvmType))
    }
}

/**
 * The checked conversion `as`: succeeds only if the target type holds the exact value, otherwise it
 * throws `emerge.core.ArithmeticError`.
 */
private fun buildIntegerAsFn(from: ConversionIntegerType, to: ConversionIntegerType): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmIntegerType>> = KotlinLlvmFunction.define(
    "emerge.core.${from.emergeName}::as${to.emergeName}",
    EmergeFallibleCallResult.WithValue(to.llvmType),
) {
    fallibleFunctionAttributes()

    val self by param(from.llvmType)

    body {
        val result = convertIntegerLossy(self, to.llvmType)

        val wordNBits = EmergeSWordType.getNBitsInContext(context).toInt()
        val fromNBits = from.llvmType.getNBitsInContext(context)
        val toNBits = to.llvmType.getNBitsInContext(context)
        val commonType = if (fromNBits >= toNBits) from.llvmType else to.llvmType
        val valueAtCommonWidth = when {
            fromNBits >= toNBits -> self.reinterpretAs(commonType)
            from.isSigned -> enlargeSigned(self, commonType)
            else -> enlargeUnsigned(self, commonType)
        }

        var fits: LlvmValue<LlvmBooleanType>? = null

        if (!(from.isSigned && !to.isSigned && toNBits >= fromNBits)) {
            // a signed value that is not negative always fits the wider or equally wide unsigned target,
            // so the upper bound is relevant only otherwise
            val upperPredicate = if (from.isSigned) {
                LlvmIntPredicate.SIGNED_LESS_THAN_OR_EQUAL
            } else {
                LlvmIntPredicate.UNSIGNED_LESS_THAN_OR_EQUAL
            }
            fits = icmp(valueAtCommonWidth, upperPredicate, context.integerConstant(commonType, to.getMaxValue(wordNBits)))
        }

        if (from.isSigned) {
            // negative values never fit an unsigned target; the minimum of a signed target is relevant
            // for the sign-extended value
            val lowerBound = if (to.isSigned) to.getMinValue(wordNBits) else BigInteger.ZERO
            val lowerCheck = icmp(
                valueAtCommonWidth,
                LlvmIntPredicate.SIGNED_GREATER_THAN_OR_EQUAL,
                context.integerConstant(commonType, lowerBound),
            )
            fits = fits?.let { and(it, lowerCheck) } ?: lowerCheck
        }

        checkNotNull(fits) // one of the two checks always applies

        conditionalBranch(
            condition = not(fits),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("${from.emergeName} is out of range for ${to.emergeName}")
                ))
            },
        )

        ret(fallibleSuccess(result))
    }
}

private fun buildIntegerToFloatFn(from: ConversionIntegerType, to: ConversionFloatType, emergeFunctionName: String) = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmType>(
    "emerge.core.${from.emergeName}::$emergeFunctionName",
    to.llvmType,
) {
    instructionAliasAttributes()

    val self by param(from.llvmType)

    body {
        ret(convertIntegerToFloat(self, to.llvmType))
    }
}

/**
 * The checked conversion `as` from an integer to a float: succeeds only if the value is exactly
 * representable, otherwise it throws `emerge.core.ArithmeticError`.
 */
private fun buildIntegerAsFloatFn(from: ConversionIntegerType, to: ConversionFloatType): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmType>> = KotlinLlvmFunction.define(
    "emerge.core.${from.emergeName}::as${to.emergeName}",
    EmergeFallibleCallResult.WithValue(to.llvmType),
) {
    fallibleFunctionAttributes()

    val self by param(from.llvmType)

    body {
        val result = convertIntegerToFloat(self, to.llvmType)

        // a non-zero value is exactly representable iff the bits from its lowest to its highest set bit
        // fit in the mantissa. Rounding to the float and back does not detect this: e.g. U64.max()
        // rounds to 2^64, which saturates back to U64.max()
        val magnitude = if (from.isSigned) {
            select(
                icmp(
                    self,
                    LlvmIntPredicate.SIGNED_GREATER_THAN_OR_EQUAL,
                    context.integerConstant(from.llvmType, BigInteger.ZERO),
                ),
                self,
                sub(context.integerConstant(from.llvmType, BigInteger.ZERO), self),
            )
        } else {
            self
        }
        val countTrailingZerosIntrinsic = LlvmIntrinsic(
            "llvm.cttz.*",
            listOf(from.llvmType),
            listOf(from.llvmType, LlvmBooleanType),
            from.llvmType,
        )
        val countLeadingZerosIntrinsic = LlvmIntrinsic(
            "llvm.ctlz.*",
            listOf(from.llvmType),
            listOf(from.llvmType, LlvmBooleanType),
            from.llvmType,
        )
        val lowestSetBit = call(countTrailingZerosIntrinsic, listOf(magnitude, context.i1(false)))
        val highestSetBit = sub(
            context.integerConstant(from.llvmType, BigInteger.valueOf((from.llvmType.getNBitsInContext(context) - 1u).toLong())),
            call(countLeadingZerosIntrinsic, listOf(magnitude, context.i1(false))),
        )
        val fits = or(
            isZero(self),
            icmp(
                sub(highestSetBit, lowestSetBit),
                LlvmIntPredicate.UNSIGNED_LESS_THAN_OR_EQUAL,
                context.integerConstant(from.llvmType, BigInteger.valueOf((to.nMantissaBits - 1).toLong())),
            ),
        )

        conditionalBranch(
            condition = not(fits),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("${from.emergeName} is not exactly representable as ${to.emergeName}")
                ))
            },
        )

        ret(fallibleSuccess(result))
    }
}

/**
 * The checked conversion `as` from a float to an integer: succeeds only if the value is integral and
 * within the range of the target, otherwise it throws `emerge.core.ArithmeticError`. NaN fails, too.
 */
private fun buildFloatAsIntegerFn(from: ConversionFloatType, to: ConversionIntegerType): KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmIntegerType>> = KotlinLlvmFunction.define(
    "emerge.core.${from.emergeName}::as${to.emergeName}",
    EmergeFallibleCallResult.WithValue(to.llvmType),
) {
    fallibleFunctionAttributes()

    val self by param(from.llvmType)

    body {
        val toNBits = to.llvmType.getNBitsInContext(context)

        // these bounds are powers of two and exactly representable; the ordered comparisons fail for NaN
        val lowerBound = if (to.isSigned) -Math.pow(2.0, (toNBits - 1u).toDouble()) else 0.0
        val upperBound = Math.pow(2.0, (toNBits - if (to.isSigned) 1u else 0u).toDouble())
        val inRange = and(
            fcmp(self, LlvmRealPredicate.OGE, context.floatConstant(from.llvmType, lowerBound)),
            fcmp(self, LlvmRealPredicate.OLT, context.floatConstant(from.llvmType, upperBound)),
        )

        // fptosi / fptoui have no defined result outside the range of the target, so the range is
        // checked before their result is used
        conditionalBranch(
            condition = not(inRange),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("${from.emergeName} is not an integral value in the range of ${to.emergeName}")
                ))
            },
        )

        val asInteger = if (to.isSigned) convertFloatToIntSigned(self, to.llvmType) else convertFloatToIntUnsigned(self, to.llvmType)
        val backToFloat = if (to.isSigned) {
            convertIntToFloatSigned(asInteger, from.llvmType)
        } else {
            convertIntToFloatUnsigned(asInteger, from.llvmType)
        }

        // converting back yields the same value iff the conversion kept the exact value, i.e. iff it was integral
        conditionalBranch(
            condition = not(fcmp(self, LlvmRealPredicate.OEQ, backToFloat)),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("${from.emergeName} is not an integral value in the range of ${to.emergeName}")
                ))
            },
        )

        ret(fallibleSuccess(asInteger))
    }
}

/** `toLossy` from a float to an integer: the fraction is dropped, out-of-range values saturate, NaN gives 0. */
private fun buildFloatToIntegerLossyFn(from: ConversionFloatType, to: ConversionIntegerType) = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmIntegerType>(
    "emerge.core.${from.emergeName}::to${to.emergeName}Lossy",
    to.llvmType,
) {
    instructionAliasAttributes()

    val self by param(from.llvmType)

    body {
        // saturating conversion: the target's minimum / maximum outside its range, 0 for NaN
        val saturatingConversion = LlvmIntrinsic(
            if (to.isSigned) "llvm.fptosi.sat.*" else "llvm.fptoui.sat.*",
            listOf(to.llvmType, from.llvmType),
            listOf(from.llvmType),
            to.llvmType,
        )
        ret(call(saturatingConversion, listOf(self)))
    }
}

/** `toF64`: lossless, as every F32 value is exactly representable in F64. */
private val convert_f32_to_f64 = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmType>(
    "emerge.core.F32::toF64",
    LlvmF64Type,
) {
    instructionAliasAttributes()

    val self by param(LlvmF32Type)

    body {
        ret(enlargeFloat(self, LlvmF64Type))
    }
}

/**
 * The checked conversion `as` from F64 to F32: succeeds only if the value is exactly representable,
 * otherwise it throws `emerge.core.ArithmeticError`.
 */
private val convert_f64_to_f32_as: KotlinLlvmFunction<EmergeLlvmContext, EmergeFallibleCallResult.WithValue<LlvmF32Type>> = KotlinLlvmFunction.define(
    "emerge.core.F64::asF32",
    EmergeFallibleCallResult.WithValue(LlvmF32Type),
) {
    fallibleFunctionAttributes()

    val self by param(LlvmF64Type)

    body {
        val result = truncateFloat(self, LlvmF32Type)

        // fptrunc has no defined result beyond the range of F32, so the range is checked before the
        // result is used; NaN fails these ordered comparisons
        val inRange = and(
            fcmp(self, LlvmRealPredicate.OLE, context.floatConstant(LlvmF64Type, f32ConversionType.maxValue)),
            fcmp(self, LlvmRealPredicate.OGE, context.floatConstant(LlvmF64Type, f32ConversionType.minValue)),
        )
        conditionalBranch(
            condition = not(inRange),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("F64 is not exactly representable as F32")
                ))
            },
        )

        val backToF64 = enlargeFloat(result, LlvmF64Type)
        conditionalBranch(
            condition = not(fcmp(self, LlvmRealPredicate.OEQ, backToF64)),
            ifTrue = {
                inlineThrow(context.arithmeticErrorClazz, listOf(
                    context.emergeStringLiteral("F64 is not exactly representable as F32")
                ))
            },
        )

        ret(fallibleSuccess(result))
    }
}

/** `toF32Lossy`: rounds to the nearest F32; values beyond the range of F32 give infinity, NaN gives NaN. */
private val convert_f64_to_f32_lossy = KotlinLlvmFunction.define<EmergeLlvmContext, LlvmType>(
    "emerge.core.F64::toF32Lossy",
    LlvmF32Type,
) {
    instructionAliasAttributes()

    val self by param(LlvmF64Type)

    body {
        val truncated = truncateFloat(self, LlvmF32Type)
        val inRange = and(
            fcmp(self, LlvmRealPredicate.OLE, context.floatConstant(LlvmF64Type, f32ConversionType.maxValue)),
            fcmp(self, LlvmRealPredicate.OGE, context.floatConstant(LlvmF64Type, f32ConversionType.minValue)),
        )
        val isNaN = fcmp(self, LlvmRealPredicate.UNE, self)
        val isNegative = fcmp(self, LlvmRealPredicate.OLT, context.floatConstant(LlvmF64Type, 0.0))
        val overflow = select(
            isNegative,
            context.floatConstant(LlvmF32Type, Double.NEGATIVE_INFINITY),
            context.floatConstant(LlvmF32Type, Double.POSITIVE_INFINITY),
        )
        // fptrunc has no defined result beyond the range of F32; it gives infinity here instead
        val result = select(
            inRange,
            truncated,
            select(isNaN, context.floatConstant(LlvmF32Type, Double.NaN), overflow),
        )
        ret(result)
    }
}

private val integerConversionFunctions: List<KotlinLlvmFunction<EmergeLlvmContext, out LlvmType>> by lazy {
    conversionIntegerTypes.flatMap { from ->
        conversionIntegerTypes
            .filter { it != from }
            .flatMap { to ->
                if (isLosslessIntegerConversion(from, to)) {
                    listOf(buildIntegerToFn(from, to))
                } else {
                    listOf(buildIntegerAsFn(from, to), buildIntegerToLossyFn(from, to))
                }
            }
    }
}

private val floatConversionFunctions: List<KotlinLlvmFunction<EmergeLlvmContext, out LlvmType>> by lazy {
    val intToFloat = conversionIntegerTypes.flatMap { from ->
        conversionFloatTypes.flatMap { to ->
            if (isLosslessIntegerToFloatConversion(from, to)) {
                listOf(buildIntegerToFloatFn(from, to, "to${to.emergeName}"))
            } else {
                listOf(
                    buildIntegerAsFloatFn(from, to),
                    buildIntegerToFloatFn(from, to, "to${to.emergeName}Lossy"),
                )
            }
        }
    }
    val floatToInt = conversionIntegerTypes.flatMap { to ->
        conversionFloatTypes.flatMap { from ->
            listOf(buildFloatAsIntegerFn(from, to), buildFloatToIntegerLossyFn(from, to))
        }
    }
    intToFloat + floatToInt + listOf(convert_f32_to_f64, convert_f64_to_f32_as, convert_f64_to_f32_lossy)
}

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
private val shiftLeft_uWord = buildShiftLeftFn("UWord", EmergeUWordType)
private val shiftLeft_sWord = buildShiftLeftFn("SWord", EmergeSWordType)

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
private val logicalShiftRight_uWord = buildLogicalBitShiftRightFn("UWord", EmergeUWordType)
private val logicalShiftRight_sWord = buildLogicalBitShiftRightFn("SWord", EmergeSWordType)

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

private fun <T : LlvmType> buildCopyFunction(typeSimpleName: String, llvmType: T) = KotlinLlvmFunction.define<EmergeLlvmContext, T>(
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
private val copy_f32 = buildCopyFunction("F32", LlvmF32Type)
private val copy_f64 = buildCopyFunction("F64", LlvmF64Type)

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
        ret(context.sWord(-(1L shl (EmergeSWordType.getNBitsInContext(context).toInt() - 1))))
    }
}

private val sword_max = KotlinLlvmFunction.define<EmergeLlvmContext, EmergeSWordType>(
    "emerge.core.SWord::max",
    EmergeSWordType,
) {
    instructionAliasAttributes()

    body {
        ret(context.sWord((1L shl (EmergeSWordType.getNBitsInContext(context).toInt() - 1)) - 1))
    }
}

private fun BigInteger.ulongValueExact(): ULong {
    require(this <= ULong.MAX_VALUE.toBigInteger())
    return this.toLong().toULong()
}