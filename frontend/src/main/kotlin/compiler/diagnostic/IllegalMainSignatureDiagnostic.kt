package compiler.diagnostic

import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * @param problem what is wrong with the function named `main`; it has to be suitable to start a program, as any
 * module can be the one that does
 */
class IllegalMainSignatureDiagnostic(
    span: Span,
    problem: String = "has unsupported parameters. It can declare the root token and " +
        "`const Array<${EmergeConstants.CoreModule.OS_STRING_TYPE_NAME.simpleName}>` as arguments, " +
        "each at most once and in any order; for example: " +
        "fn main(world: mut ${EmergeConstants.PlatformModule.WORLD_TYPE_NAME}, " +
        "args: const Array<${EmergeConstants.CoreModule.OS_STRING_TYPE_NAME.simpleName}>)",
) : Diagnostic(
    Severity.ERROR,
    "The main function $problem",
    span,
)
