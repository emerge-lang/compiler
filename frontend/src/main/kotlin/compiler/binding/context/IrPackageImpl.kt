package compiler.binding.context

import compiler.InternalCompilerError
import compiler.binding.BoundVisibility
import io.github.tmarsteel.emerge.backend.api.ir.IrIntegerLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrBooleanLiteralExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrNullLiteralExpression
import compiler.binding.IrCodeChunkImpl
import compiler.binding.expression.BoundExpression
import compiler.binding.misc_ir.IrCreateStrongReferenceStatementImpl
import compiler.binding.misc_ir.IrCreateTemporaryValueImpl
import compiler.binding.misc_ir.IrImplicitEvaluationExpressionImpl
import compiler.binding.misc_ir.IrTemporaryValueReferenceImpl
import compiler.binding.misc_ir.convertOwnedValue
import io.github.tmarsteel.emerge.backend.api.CodeGenerationException
import io.github.tmarsteel.emerge.backend.api.ir.IrBaseType
import io.github.tmarsteel.emerge.backend.api.ir.IrClass
import io.github.tmarsteel.emerge.backend.api.ir.IrExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrFunction
import io.github.tmarsteel.emerge.backend.api.ir.IrGlobalVariable
import io.github.tmarsteel.emerge.backend.api.ir.IrInterface
import io.github.tmarsteel.emerge.backend.api.ir.IrOverloadGroup
import io.github.tmarsteel.emerge.backend.api.ir.IrPackage
import io.github.tmarsteel.emerge.backend.api.ir.IrVariableDeclaration
import io.github.tmarsteel.emerge.backend.api.ir.independentEquals
import io.github.tmarsteel.emerge.common.CanonicalElementName

internal class IrPackageImpl(
    packageContext: PackageContext,
) : IrPackage {
    override val name: CanonicalElementName.Package = packageContext.packageName
    override val functions: Set<IrOverloadGroup<IrFunction>> = packageContext
        .allToplevelFunctionOverloadSets
        .map { it.toBackendIr() }
        .toSet()

    private val irBaseTypes: Sequence<IrBaseType> = packageContext.sourceFiles
        .flatMap { it.context.types }
        .map { it.toBackendIr() }

    override val classes: Set<IrClass> = irBaseTypes
        .filterIsInstance<IrClass>()
        .toSet()

    override val interfaces: Set<IrInterface> = irBaseTypes
        .filterIsInstance<IrInterface>()
        .toSet()

    override val variables: Set<IrGlobalVariable> = packageContext.sourceFiles
        .flatMap { it.context.variables }
        // for the same reason as in BoundOverloadSet.toBackendIr
        .sortedByDescending { it.visibility is BoundVisibility.ExportedScope }
        .map { it.toBackendIrGlobal(packageContext.packageName) }
        .toSet()

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (javaClass != other?.javaClass) return false

        other as IrPackageImpl

        return name == other.name
    }

    override fun hashCode(): Int {
        return name.hashCode()
    }

    override fun toString() = name.toString()
}

internal class IrGlobalVariableImpl(
    override val name: CanonicalElementName.Global,
    override val declaration: IrVariableDeclaration,
    private val boundInitialValue: BoundExpression<*>,
) : IrGlobalVariable {
    /** evaluates to a value of the type of the [declaration], that lives as long as the program */
    override val initializer: IrExpression get() {
        val value = boundInitialValue.toBackendIrExpression()
        val isAlwaysAlive = boundInitialValue.isEvaluationResultReferenceCounted || boundInitialValue.isEvaluationResultAnchored
        if (isAlwaysAlive && value.evaluatesTo.independentEquals(declaration.type)) {
            // this includes the literals that the backend can initialize the variable with without running code
            return value
        }

        val valueTemporary = IrCreateTemporaryValueImpl(value)
        val convertedTemporary = convertOwnedValue(valueTemporary, declaration.type)
        return IrImplicitEvaluationExpressionImpl(
            IrCodeChunkImpl(listOfNotNull(
                valueTemporary,
                IrCreateStrongReferenceStatementImpl(valueTemporary).takeUnless { boundInitialValue.isEvaluationResultReferenceCounted },
                convertedTemporary,
            )),
            IrTemporaryValueReferenceImpl(convertedTemporary),
        )
    }
    override val needsCodeToInitialize by lazy {
        when (initializer) {
            is IrIntegerLiteralExpression,
            is IrBooleanLiteralExpression,
            is IrNullLiteralExpression -> false
            else -> true
        }
    }
    override val declaredAt = boundInitialValue.declaration.span
}

/** A global variable in a module that is compiled already */
internal class IrCompiledGlobalVariableImpl(
    override val name: CanonicalElementName.Global,
    override val declaration: IrVariableDeclaration,
    override val needsCodeToInitialize: Boolean,
) : IrGlobalVariable {
    override val initializer: IrExpression get() = throw InternalCompilerError("The initializers of variables in other modules are not available")
    override val declaredAt get() = declaration.declaredAt
}
