package compiler.compiler.binding

import compiler.compiler.negative.moduleBackendIrAssumingNoErrors
import compiler.compiler.negative.validateModule
import io.github.tmarsteel.emerge.backend.api.ir.IrAssignmentStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrCodeChunk
import io.github.tmarsteel.emerge.backend.api.ir.IrConditionalBranch
import io.github.tmarsteel.emerge.backend.api.ir.IrCreateTemporaryValue
import io.github.tmarsteel.emerge.backend.api.ir.IrDropStrongReferenceStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrExpressionSideEffectsStatement
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable
import io.github.tmarsteel.emerge.backend.api.ir.IrImplicitEvaluationExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrLoop
import io.github.tmarsteel.emerge.backend.api.ir.IrModule
import io.github.tmarsteel.emerge.backend.api.ir.IrTryCatchExpression
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.shouldBeEmpty
import io.kotest.matchers.collections.shouldHaveSize
import io.kotest.matchers.shouldBe

class InitializationIrTests : FreeSpec({
    val module: IrModule = validateModule("""
        class Thing {}
        intrinsic fn cond() -> Bool
        intrinsic fn makeEx() -> own Throwable

        fn writeThenReturn() {
            var x: mut Thing
            if cond() {
                set x = Thing()
                return
            }
            set x = Thing()
        }

        fn initializedOnContinuingPath() {
            var x: mut Thing
            if cond() {
                return
            } else {
                set x = Thing()
            }
            set x = Thing()
        }

        fn writeBeforeCaughtThrow() {
            var x: mut Thing
            try {
                set x = Thing()
                throw makeEx()
            } catch e {
            }
            set x = Thing()
        }

        class WriteBeforeCaughtThrow {
            var value: mut Thing

            constructor {
                try {
                    set self.value = Thing()
                    throw makeEx()
                } catch e {
                }
                set self.value = Thing()
            }
        }

        class WriteThenThrow {
            cond: Bool = init
            var value: mut Thing

            constructor {
                if self.cond {
                    set self.value = Thing()
                    throw makeEx()
                }
                set self.value = Thing()
            }
        }

        class InitializedOnContinuingPath {
            cond: Bool = init
            var value: mut Thing

            constructor {
                if self.cond {
                    throw makeEx()
                } else {
                    set self.value = Thing()
                }
                set self.value = Thing()
            }
        }
    """.trimIndent()).moduleBackendIrAssumingNoErrors()

    val pkg = module.packages.single()

    fun functionBody(name: String): IrCodeChunk = pkg.functions
        .single { it.canonicalName.simpleName == name }
        .overloads.single()
        .body!!

    fun variableAssignments(functionName: String): List<AssignmentWithPreviousValueDrops> {
        return assignmentsWithPreviousValueDrops(functionBody(functionName)) { assignment ->
            val target = assignment.target as? IrAssignmentStatement.Target.Variable
            target?.declaration?.name == "x"
        }
    }

    fun memberAssignments(className: String): List<AssignmentWithPreviousValueDrops> {
        val clazz = pkg.classes.single { it.canonicalName.simpleName == className }
        val member = clazz.memberVariables.single { it.name == "value" }
        val fieldId = (member.readStrategy as IrClass.MemberVariable.AccessStrategy.BareField).fieldId
        return assignmentsWithPreviousValueDrops(clazz.constructor.body!!) { assignment ->
            val target = assignment.target as? IrAssignmentStatement.Target.ClassField
            target?.field?.id == fieldId
        }
    }

    "a variable write followed by return causes no previous-value drop on the continuing path" {
        val assignments = variableAssignments("writeThenReturn")
        assignments.shouldHaveSize(2)
        assignments.forEach { it.previousValueDrops.shouldBeEmpty() }
    }

    "a definitely initialized continuing path drops a non-null previous variable value" {
        val assignments = variableAssignments("initializedOnContinuingPath")
        assignments.shouldHaveSize(2)
        assignments[0].previousValueDrops.shouldBeEmpty()
        assignments[1].previousValueDrops.single().reference.type.isNullable shouldBe false
    }

    "a write before a caught throw retains a nullable previous-value drop" {
        val assignments = variableAssignments("writeBeforeCaughtThrow")
        assignments.shouldHaveSize(2)
        assignments[0].previousValueDrops.shouldBeEmpty()
        assignments[1].previousValueDrops.single().reference.type.isNullable shouldBe true
    }

    "a member write before a caught throw retains a nullable previous-value drop" {
        val assignments = memberAssignments("WriteBeforeCaughtThrow")
        assignments.shouldHaveSize(2)
        assignments[0].previousValueDrops.shouldBeEmpty()
        assignments[1].previousValueDrops.single().reference.type.isNullable shouldBe true
    }

    "a member write followed by throw causes no previous-value drop on the continuing path" {
        val assignments = memberAssignments("WriteThenThrow")
        assignments.shouldHaveSize(2)
        assignments.forEach { it.previousValueDrops.shouldBeEmpty() }
    }

    "a definitely initialized continuing path drops a non-null previous member value" {
        val assignments = memberAssignments("InitializedOnContinuingPath")
        assignments.shouldHaveSize(2)
        assignments[0].previousValueDrops.shouldBeEmpty()
        assignments[1].previousValueDrops.single().reference.type.isNullable shouldBe false
    }
})

private data class AssignmentWithPreviousValueDrops(
    val assignment: IrAssignmentStatement,
    val previousValueDrops: List<IrDropStrongReferenceStatement>,
)

/**
 * Finds targeted assignments and the drops in the component immediately before each one. Both assignment implementations
 * place their previous-value drop there; drops for scope cleanup are elsewhere and are deliberately not counted.
 */
private fun assignmentsWithPreviousValueDrops(
    root: IrExecutable,
    include: (IrAssignmentStatement) -> Boolean,
): List<AssignmentWithPreviousValueDrops> {
    val result = ArrayList<AssignmentWithPreviousValueDrops>()

    fun visit(node: Any) {
        when (node) {
            is IrCodeChunk -> node.components.forEachIndexed { index, component ->
                if (component is IrAssignmentStatement && include(component)) {
                    val previousValueDrops = when (val previous = node.components.getOrNull(index - 1)) {
                        is IrDropStrongReferenceStatement -> listOf(previous)
                        is IrCodeChunk -> previous.components.filterIsInstance<IrDropStrongReferenceStatement>()
                        else -> emptyList()
                    }
                    result.add(AssignmentWithPreviousValueDrops(component, previousValueDrops))
                }
                visit(component)
            }
            is IrConditionalBranch -> {
                visit(node.thenBranch)
                node.elseBranch?.let(::visit)
            }
            is IrLoop -> visit(node.body)
            is IrExpressionSideEffectsStatement -> visit(node.expression)
            is IrTryCatchExpression -> {
                visit(node.fallibleCode)
                visit(node.catchpad)
            }
            is IrImplicitEvaluationExpression -> visit(node.code)
            is IrCreateTemporaryValue -> visit(node.value)
            else -> {}
        }
    }

    visit(root)
    return result
}
