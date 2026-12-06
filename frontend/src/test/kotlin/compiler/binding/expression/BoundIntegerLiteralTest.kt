package compiler.compiler.binding.expression

import compiler.ast.expression.NumericLiteralExpression
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.expression.BoundIntegerLiteral
import compiler.binding.type.CoreTypes
import compiler.compiler.negative.FailTestOnFindingDiagnosis
import compiler.compiler.negative.emptySoftwareContext
import compiler.lexer.NumericLiteralToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.kotest.core.spec.style.FreeSpec
import java.math.BigInteger
import kotlin.random.Random

/**
 * A context of the real core module. Not a mock: mocking concrete compiler classes makes mockk instrument them
 * JVM-wide, which slows down all other tests running in the same JVM.
 */
private val coreContext: ExecutionScopedCTContext by lazy {
    emptySoftwareContext()
        .getRegisteredModule(EmergeConstants.CoreModule.NAME)
        .sourceFiles
        .first()
        .context
}

class BoundIntegerLiteralTest : FreeSpec({
    val swCtx = coreContext.swCtx
    val signedRanges = listOf(CoreTypes.S8_RANGE, CoreTypes.S16_RANGE, CoreTypes.S32_RANGE, CoreTypes.S64_RANGE)
    val unsignedRanges = listOf(CoreTypes.U8_RANGE, CoreTypes.U16_RANGE, CoreTypes.U32_RANGE, CoreTypes.U64_RANGE)
    check(CoreTypes.SWORD_SAFE_RANGE in signedRanges && CoreTypes.UWORD_SAFE_RANGE in unsignedRanges)
    val signedBaseTypes = listOf(swCtx.s8, swCtx.s16, swCtx.s32, swCtx.s64)

    "accepts bit-length-wise fitting numbers" - {
        for (base in listOf(2u, 16u)) {
            for ((signedRange, unsignedRange, baseType) in signedRanges.tripleZip(unsignedRanges, signedBaseTypes)) {
                val baseTypeRef = baseType.getBoundReferenceAssertNoTypeParameters(Span.UNKNOWN)
                "type S${unsignedRange.endInclusive.bitLength()}, source base $base" {
                    val rangeToTest = (signedRange.endInclusive + BigInteger.ONE) .. unsignedRange.endInclusive
                    for (largeFittingValue in rangeToTest.randomSample()) {
                        val boundNode = BoundIntegerLiteral(
                            coreContext,
                            NumericLiteralExpression(NumericLiteralToken(Span.UNKNOWN, largeFittingValue.toString(base.toInt()))),
                            largeFittingValue,
                            base,
                            emptySet(),
                        )
                        boundNode.semanticAnalysisPhase1(FailTestOnFindingDiagnosis)
                        boundNode.setExpectedEvaluationResultType(baseTypeRef, FailTestOnFindingDiagnosis)
                        boundNode.semanticAnalysisPhase2(FailTestOnFindingDiagnosis)
                        boundNode.semanticAnalysisPhase3(FailTestOnFindingDiagnosis)
                    }
                }
            }
        }
    }
})

private fun ClosedRange<BigInteger>.randomSample(): Sequence<BigInteger> = sequence {
    check(start >= BigInteger.ZERO && endInclusive > BigInteger.ZERO)
    val yielded = mutableSetOf<BigInteger>(start)
    yield(start)
    while (yielded.size < 30) {
        val next = BigInteger(1, Random.nextBytes(endInclusive.bitLength() / 8))
        if (next in this@randomSample && yielded.add(next)) {
            yield(next)
        }
    }
    if (yielded.add(endInclusive)) {
        yield(endInclusive)
    }
}

private fun <A, B, C> List<A>.tripleZip(bs: List<B>, cs: List<C>): Sequence<Triple<A, B, C>> = sequence {
    val aIt = this@tripleZip.iterator()
    val bIt = bs.iterator()
    val cIt = cs.iterator()

    while (aIt.hasNext() && bIt.hasNext() && cIt.hasNext()) {
        yield(Triple(aIt.next(), bIt.next(), cIt.next()))
    }
}
