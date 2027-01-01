package compiler.diagnostic

import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.rendering.TextSpan
import compiler.lexer.IdentifierToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName

data class SourceHint(
    val span: Span,
    val description: String? = null,
    val relativeOrderMatters: Boolean = false,
    val nLinesContext: UInt = 1u,
    val severity: Diagnostic.Severity = Diagnostic.Severity.INFO,
)

fun String.quote(): TextSpan = TextSpan("`$this`")
fun String.quoteIdentifier(): TextSpan = TextSpan("`$this`")
fun IdentifierToken.quote(): TextSpan = TextSpan("`${this.value}`")
fun CanonicalElementName.quote(): TextSpan = TextSpan("`$this`")
fun BoundTypeReference.quote(): TextSpan = TextSpan("`$this`")