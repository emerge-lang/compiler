package compiler.compiler.diagnostic.rendering

import compiler.diagnostic.SourceHint
import compiler.diagnostic.rendering.SourceQuoteWidget
import compiler.diagnostic.rendering.createBufferedMonospaceCanvas
import compiler.lexer.MemoryLexerSourceFile
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe

class SourceQuoteWidgetTest : FreeSpec({
    val file = MemoryLexerSourceFile(
        "test.em",
        CanonicalElementName.Package(listOf("testmodule")),
        (1..20).joinToString("\n") { "line$it" },
    )

    /** @return what is in the gutter in each line of a quote with a single character marked in each of [lineNumbers] */
    fun gutterOfQuoteWithHintsAt(vararg lineNumbers: UInt): List<String> {
        val widget = SourceQuoteWidget(file)
        lineNumbers.forEach { widget.addHint(SourceHint(Span(file, it, 1u, it, 1u))) }
        val canvas = createBufferedMonospaceCanvas()
        widget.render(canvas)
        return canvas.toString().lines().filter { '|' in it }.map { it.substringBefore('|').trim() }.dropLastWhile { it.isEmpty() }
    }

    "sections that aren't adjacent are separated" {
        gutterOfQuoteWithHintsAt(3u, 12u) shouldBe listOf("2", "3", "", "4", "...", "11", "12", "", "13")
    }

    "adjacent and overlapping sections are not separated" {
        gutterOfQuoteWithHintsAt(3u, 6u) shouldBe listOf("2", "3", "", "4", "5", "6", "", "7")
        gutterOfQuoteWithHintsAt(3u, 4u) shouldBe listOf("2", "3", "", "4", "", "5")
    }

    "without the source code, only the location is shown" {
        val missingFile = MemoryLexerSourceFile("missing.em", CanonicalElementName.Package(listOf("testmodule")), "")
        val widget = SourceQuoteWidget(missingFile)
        widget.addHint(SourceHint(Span(missingFile, 12u, 3u, 12u, 5u), "declared here"))
        val canvas = createBufferedMonospaceCanvas()
        widget.render(canvas)
        canvas.toString().trim() shouldBe "${Span(missingFile, 12u, 3u, 12u, 5u).fileLineColumnText}: declared here"
    }

    "a single section has no separator" {
        gutterOfQuoteWithHintsAt(10u) shouldBe listOf("9", "10", "", "11")
    }
})
