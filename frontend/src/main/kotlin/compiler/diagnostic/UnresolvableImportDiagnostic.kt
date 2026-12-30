package compiler.diagnostic

import compiler.lexer.IdentifierToken
import io.github.tmarsteel.emerge.common.CanonicalElementName

data class UnresolvableImportDiagnostic(
    val packageName: CanonicalElementName.Package,
    val symbol: IdentifierToken,
    /** whether there is such a declaration, but it is not exported from a module that is compiled already */
    val isHidden: Boolean = false,
) : Diagnostic(
    Severity.ERROR,
    if (isHidden) "${symbol.quote()} in package ${packageName.quote()} is not exported, it cannot be accessed from other modules" else "Could not find a function, type or variable with the name ${symbol.quote()} in package ${packageName.quote()}",
    symbol.span,
) {
    override fun toString() = super.toString()
}