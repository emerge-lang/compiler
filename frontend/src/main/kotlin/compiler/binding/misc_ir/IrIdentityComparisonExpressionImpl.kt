package compiler.binding.misc_ir

import io.github.tmarsteel.emerge.backend.api.ir.IrIdentityComparisonExpression
import io.github.tmarsteel.emerge.backend.api.ir.IrTemporaryValueReference
import io.github.tmarsteel.emerge.backend.api.ir.IrType

class IrIdentityComparisonExpressionImpl(
    override val lhs: IrTemporaryValueReference,
    override val rhs: IrTemporaryValueReference,
    override val evaluatesTo: IrType,
) : IrIdentityComparisonExpression
