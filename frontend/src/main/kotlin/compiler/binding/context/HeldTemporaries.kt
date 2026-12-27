package compiler.binding.context

import compiler.binding.IrCodeChunkImpl
import compiler.lexer.Span
import io.github.tmarsteel.emerge.backend.api.ir.IrExecutable

/**
 * The temporary values that an expression or statement has evaluated and still holds, while the code for its other
 * parts is generated. These parts can leave the expression: something in them throws, or they contain a `return`,
 * `break` or `continue`. The code that would release the temporaries is not reached then, so it is deferred.
 * @see holdingTemporaries
 */
class HeldTemporaries(private val context: ExecutionScopedCTContext) {
    private val deferred = ArrayList<DeferrableExecutable>()

    /**
     * To be called after the code that evaluates the temporary was generated, and before the code that is executed next is.
     * @param releaseCode what the expression or statement does at its end to release the temporary
     */
    fun hold(span: Span, releaseCode: List<IrExecutable>) {
        if (releaseCode.isEmpty()) {
            return
        }

        val code = object : DeferrableExecutable {
            override val span = span
            override fun toBackendIrStatement(): IrExecutable = IrCodeChunkImpl(releaseCode)
        }
        context.addTemporaryDeferredCode(code)
        deferred.add(code)
    }

    fun removeAll() {
        while (deferred.isNotEmpty()) {
            context.removeTemporaryDeferredCode(deferred.removeLast())
        }
    }
}

/**
 * @receiver the context of the expression or statement that holds the temporaries; the contexts of the code generated in
 * [generateIr] have to derive from it. So a `try` or a loop in that code is left without releasing the temporaries.
 * @param generateIr generates the code that is executed while the temporaries are held, in order of execution
 */
inline fun <R> ExecutionScopedCTContext.holdingTemporaries(generateIr: (HeldTemporaries) -> R): R {
    val temporaries = HeldTemporaries(this)
    try {
        return generateIr(temporaries)
    } finally {
        temporaries.removeAll()
    }
}
