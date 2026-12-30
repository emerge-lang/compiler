package compiler.diagnostic

import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * @param problem what is wrong with the function named `main`; it has to be suitable to start a program, as any
 * module can be the one that does
 */
class IllegalMainSignatureDiagnostic(
    span: Span,
    problem: String = "takes no parameter, or the root token as its only one: " +
        "fn main(world: mut ${EmergeConstants.PlatformModule.WORLD_TYPE_NAME})",
) : Diagnostic(
    Severity.ERROR,
    "The main function $problem",
    span,
)
