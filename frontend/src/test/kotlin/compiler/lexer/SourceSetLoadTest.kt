package compiler.compiler.lexer

import compiler.diagnostic.CollectingDiagnosis
import compiler.diagnostic.MalformedSourceEncodingDiagnostic
import compiler.lexer.LexerSourceFile
import compiler.lexer.SourceSet
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.collections.beEmpty
import io.kotest.matchers.should
import io.kotest.matchers.shouldBe
import java.nio.file.Files
import kotlin.io.path.writeBytes

class SourceSetLoadTest : FreeSpec({
    fun load(vararg bytes: Int): Pair<LexerSourceFile, List<MalformedSourceEncodingDiagnostic>> {
        val dir = Files.createTempDirectory("emerge-sourceset-test")
        try {
            dir.resolve("file.em").writeBytes(ByteArray(bytes.size) { bytes[it].toByte() })
            val diagnosis = CollectingDiagnosis()
            val files = SourceSet.load(dir, CanonicalElementName.Package(listOf("testmodule")), diagnosis)
            return Pair(files.single(), diagnosis.findings.map { it as MalformedSourceEncodingDiagnostic })
        } finally {
            dir.toFile().deleteRecursively()
        }
    }

    fun bytesOf(text: String): IntArray = text.toByteArray(Charsets.UTF_8).map { it.toInt() and 0xFF }.toIntArray()

    "valid UTF-8" {
        val (file, diagnostics) = load(*bytesOf("aä€😀\n"))
        diagnostics should beEmpty()
        file.content shouldBe "aä€😀\n"
    }

    "a BOM is not part of the content" {
        val (file, diagnostics) = load(0xEF, 0xBB, 0xBF, *bytesOf("a"))
        diagnostics should beEmpty()
        file.content shouldBe "a"
    }

    "malformed sequences" - {
        fun shouldReport(bytes: IntArray, vararg expectedBytes: Int) {
            val (file, diagnostics) = load(*bytesOf("a"), *bytes, *bytesOf("b"))
            file.content shouldBe "a�b"
            diagnostics.size shouldBe 1
            diagnostics.single().bytes.map { it.toInt() and 0xFF } shouldBe expectedBytes.toList()
        }

        "lone continuation byte" { shouldReport(intArrayOf(0x80), 0x80) }
        "missing continuation byte" { shouldReport(intArrayOf(0xC3), 0xC3) }
        "invalid lead byte" { shouldReport(intArrayOf(0xFF), 0xFF) }
        "overlong" { shouldReport(intArrayOf(0xC0, 0xAF), 0xC0, 0xAF) }
        "encoded surrogate" { shouldReport(intArrayOf(0xED, 0xA0, 0x80), 0xED, 0xA0, 0x80) }
        "beyond U+10FFFF" { shouldReport(intArrayOf(0xF4, 0x90, 0x80, 0x80), 0xF4, 0x90, 0x80, 0x80) }

        "truncated at the end of the file" {
            val (file, diagnostics) = load(*bytesOf("a"), 0xE2, 0x82)
            file.content shouldBe "a�"
            diagnostics.single().bytes.map { it.toInt() and 0xFF } shouldBe listOf(0xE2, 0x82)
        }
    }

    "location of the malformed sequences" {
        // columns count code points, the emoji is one column
        val (file, diagnostics) = load(
            *bytesOf("ab\n😀"), 0xC0, 0xAF, *bytesOf("c"), 0xFF, *bytesOf("\nd"), 0x80,
        )
        file.content shouldBe "ab\n😀�c�\nd�"
        diagnostics.map { Pair(it.span.fromLineNumber, it.span.fromColumnNumber) } shouldBe listOf(
            Pair(2u, 2u),
            Pair(2u, 4u),
            Pair(3u, 2u),
        )
        diagnostics.forEach {
            it.span.toLineNumber shouldBe it.span.fromLineNumber
            it.span.toColumnNumber shouldBe it.span.fromColumnNumber
        }
    }
})
