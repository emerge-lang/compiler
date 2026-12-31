package compiler.diagnostic

import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * The module that is meant to start the program has no `main` function. There is no place in the code to point at,
 * as the function that should be there is missing.
 */
class MissingMainFunctionDiagnostic(
    val moduleName: CanonicalElementName.Package,
) : Diagnostic(
    Severity.ERROR,
    "The module $moduleName is meant to start the program, but it has no main function. Declare " +
        "`fn main()`, optionally with `world: mut ${EmergeConstants.PlatformModule.WORLD_TYPE_NAME}` and/or " +
        "`args: const Array<${EmergeConstants.CoreModule.OS_STRING_TYPE_NAME.simpleName}>` parameters in it, " +
        "or name another module as the one that starts the program.",
    Span.UNKNOWN,
)
