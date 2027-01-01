package compiler.diagnostic

import compiler.diagnostic.rendering.CellBuilder
import compiler.diagnostic.rendering.MonospaceCanvas
import compiler.diagnostic.rendering.MonospaceWidget
import compiler.diagnostic.rendering.TextAlignment
import compiler.diagnostic.rendering.TextSpan
import compiler.diagnostic.rendering.createBufferedMonospaceCanvas
import compiler.diagnostic.rendering.widget
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName

abstract class Diagnostic internal constructor(
    val severity: Severity,
    open val message: String,
    val span: Span
) : Comparable<Diagnostic>, MonospaceWidget {
    override fun compareTo(other: Diagnostic): Int {
        return severity.compareTo(other.severity)
    }

    /**
     * If non-null, this diagnostic can be suppressed with `#[Suppress(<atom>)]`, where this is the canonical name
     * of the atom. Only for diagnostics of severity [Severity.WARNING] or lower.
     */
    open val suppressionKey: CanonicalElementName.BaseType? get() = null

    context(builder: CellBuilder)
    open fun renderMessage() {
        with(builder) {
            text(message)
        }
    }

    context(builder: CellBuilder)
    open fun renderBody() {
        with(builder) {
            sourceHints(SourceHint(span, severity = severity))
        }
    }

    final override fun render(canvas: MonospaceCanvas) = widget(canvas) {
        horizontalLayout(spacing = TextSpan.whitespace(1)) {
            column {
                text("($severity)", when (severity) {
                    Severity.ERROR -> theme.severityTagError
                    Severity.WARNING -> theme.severityTagWarning
                    Severity.INFO -> theme.severityTagInfo
                    else -> TextSpan.DEFAULT_STYLE
                })
            }
            column(TextAlignment.LINE_START) {
                renderMessage()
            }
        }

        assureOnBlankLine()
        appendLineBreak()
        renderBody()
    }

    /**
     * TODO: make final, so that all subclasses are forced to utilize renderMessage() and renderBody()
     */
    override fun toString(): String {
        val canvas = createBufferedMonospaceCanvas()
        render(canvas)
        return canvas.toString()
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is Diagnostic) return false

        if (javaClass != other.javaClass) return false
        if (span != other.span) return false

        return true
    }

    override fun hashCode(): Int {
        var result = span.hashCode()
        result = 31 * result + javaClass.hashCode()
        return result
    }

    enum class Severity(val level: Int) {
        CONSECUTIVE(0),
        INFO(10),
        WARNING(20),
        ERROR(30);
    }
}