package compiler.compiler.binding

import compiler.compiler.negative.moduleBackendIrAssumingNoErrors
import compiler.compiler.negative.validateModule
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrConvertOwnedValueExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateStrongReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIfExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrIntersectionType
import io.github.tmarsteel.emerge.backend.api.ir.IrModule
import io.github.tmarsteel.emerge.backend.api.ir.IrParameterizedType
import io.github.tmarsteel.emerge.backend.api.ir.IrReturnStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrSimpleType
import io.github.tmarsteel.emerge.backend.api.ir.IrTryCatchExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrType
import io.github.tmarsteel.emerge.backend.api.ir.IrUnionType
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeSameInstanceAs

/**
 * The frontend decides who owns a value, the backend how it is represented. So where an expression evaluates to the
 * result of a nested one as another type, the conversion has to show in the IR, and has to be given an owned value.
 */
class OwnedConversionIrTests : FreeSpec({
    val module: IrModule = validateModule("""
        class Obj {
            n: S32 = init
            fn getN(self) -> S32 = self.n
        }
        fn risky() -> S32 {
            throw CustomException()
        }
        class CustomException : Throwable {
            constructor {
                mixin ThrowableTrait("expected")
            }
        }
        fn mixedIf(b: Bool, n: S32) -> const Any = if (b) n else "a string"
        fn sameTypeIf(b: Bool, x: const Obj, y: const Obj) -> const Obj {
            z: const Obj = if (b) x else y
            return z
        }
        fn nullableTarget(b: Bool) {
            x: S32? = if (b) 6 else 7
        }
        fn nullBranch(b: Bool) -> S32? = if (b) 6 else null
        fn returningBranch(b: Bool) -> S32? {
            x: S32? = if (b) 6 else return null
            return x
        }
        fn mixedTry() -> const Any = try {
            risky()
        } catch e {
            "a string"
        }
        fn nested(b: Bool) -> const Any = try {
            if (b) risky() else "a string"
        } catch e {
            5
        }
        fn coalesce(x: S32?) -> S32 = x ?: 3
        fn coalesceMixed(x: S32?) -> const Any = x ?: "a string"
        fn safeCast(x: const Any) -> S32? = x as? S32
        fn nullSafeMember(x: const Obj?) -> S32? = x?.n
        fn nullSafeCall(x: const Obj?) -> S32? = x?.getN()
    """.trimIndent()).moduleBackendIrAssumingNoErrors()

    val functions = module.packages.flatMap { it.functions }.flatMap { it.overloads }

    fun body(name: String): IrCodeChunk = functions.single { it.canonicalName.simpleName == name }.body!!

    fun onlyIf(name: String): IrIfExpression = collectIr(body(name)).filterIsInstance<IrIfExpression>().single()

    fun conversionsIn(root: Any) = collectIr(root).filterIsInstance<IrConvertOwnedValueExpression>()

    "branches evaluate to the type of the entire expression" - {
        for (name in listOf(
            "mixedIf", "sameTypeIf", "nullableTarget", "nullBranch", "returningBranch", "mixedTry", "nested", "coalesce",
            "coalesceMixed", "safeCast", "nullSafeMember", "nullSafeCall",
        )) {
            name {
                val joins: List<Pair<IrExpression, List<IrExpression>>> = collectIr(body(name)).mapNotNull {
                    when (it) {
                        is IrIfExpression -> it.elseBranch?.let { elseBranch -> Pair(it, listOf(it.thenBranch, elseBranch)) }
                        is IrTryCatchExpression -> Pair(it, listOf(it.fallibleCode, it.catchpad))
                        else -> null
                    }
                }
                check(joins.isNotEmpty())
                for ((join, branches) in joins) {
                    branches
                        // these don't complete, so there is no value
                        .filter { branch -> collectIr(branch).none { it is IrReturnStatement } }
                        .map { it.evaluatesTo.nameAndNullability }
                        .forEach { it shouldBe join.evaluatesTo.nameAndNullability }
                }
            }
        }
    }

    "a borrowed value is retained, then converted" {
        val components = onlyIf("mixedIf").thenBranch.code.components
        val conversion = conversionsIn(onlyIf("mixedIf").thenBranch).single()
        val increment = components.filterIsInstance<IrCreateStrongReferenceStatement>().single()

        increment.reference shouldBeSameInstanceAs conversion.value.declaration
        val indexOfConversion = components.indexOfFirst { it is IrCreateTemporaryValue && it.value === conversion }
        (components.indexOf(increment) < indexOfConversion) shouldBe true
    }

    "branches of the same type are neither retained nor converted" {
        val ifExpr = onlyIf("sameTypeIf")
        conversionsIn(ifExpr).shouldBeEmpty()
        collectIr(ifExpr).filterIsInstance<IrCreateStrongReferenceStatement>().shouldBeEmpty()
    }

    "the type expected by the surrounding code does not add conversions to the branches" {
        onlyIf("nullableTarget").evaluatesTo.nameAndNullability shouldBe "S32"
        conversionsIn(body("nullableTarget")).shouldBeEmpty()
    }

    "each value in nested expressions is converted" {
        // the result of risky() and the 5; the string may be converted, too
        val converted = conversionsIn(body("nested")).filter { it.value.type.nameAndNullability == "S32" }
        converted shouldHaveSize 2
    }
})

private val IrType.nameAndNullability: String get() {
    val name = when (this) {
        is IrSimpleType -> baseType.canonicalName.simpleName
        is IrParameterizedType -> simpleType.baseType.canonicalName.simpleName + arguments
            .map { (name, argument) -> "$name = ${argument.variance} ${argument.type.nameAndNullability}" }
            .joinToString(", ", "<", ">")
        is IrIntersectionType -> components.map { it.nameAndNullability }.sorted().joinToString(" & ", "(", ")")
        is IrUnionType -> components.map { it.nameAndNullability }.sorted().joinToString(" | ", "(", ")")
        else -> throw UnsupportedOperationException("$this")
    }
    return if (isNullable) "$name?" else name
}
