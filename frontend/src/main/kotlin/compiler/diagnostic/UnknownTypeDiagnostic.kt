package compiler.diagnostic

import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.NamedTypeReference
import compiler.lexer.Span

class UnknownTypeDiagnostic(
    val erroneousReference: AstSimpleTypeReference,
    val fileHasErroneousImportForSimpleName: Boolean,
) : Diagnostic(
    if (fileHasErroneousImportForSimpleName) Severity.CONSECUTIVE else Severity.ERROR,
    "Cannot resolve type ${erroneousReference.simpleName}",
    when (erroneousReference) {
        is NamedTypeReference -> if (erroneousReference.declaringNameToken == null) Span.UNKNOWN else erroneousReference.declaringNameToken.span
        else -> erroneousReference.span ?: Span.UNKNOWN
    }
) {
    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (javaClass != other?.javaClass) return false

        other as UnknownTypeDiagnostic

        return erroneousReference == other.erroneousReference
    }

    override fun hashCode(): Int {
        return erroneousReference.hashCode()
    }
}