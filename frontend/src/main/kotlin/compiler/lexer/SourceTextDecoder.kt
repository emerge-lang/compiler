package compiler.lexer

import java.io.ByteArrayOutputStream
import java.nio.ByteBuffer
import java.nio.CharBuffer
import java.nio.charset.Charset
import java.nio.charset.CodingErrorAction

/**
 * Decodes source text strictly: unlike a [java.io.Reader], doesn't silently replace malformed input.
 */
internal class SourceTextDecoder(val charset: Charset) {
    /**
     * @return the decoded text, with each malformed byte sequence replaced by U+FFFD, so that lexing and
     * parsing can still go on and find further errors.
     */
    fun decode(bytes: ByteArray): Result {
        val decoder = charset.newDecoder()
            .onMalformedInput(CodingErrorAction.REPORT)
            .onUnmappableCharacter(CodingErrorAction.REPORT)
        val input = ByteBuffer.wrap(bytes)
        val chunk = CharBuffer.allocate(CHUNK_SIZE)
        val text = StringBuilder(bytes.size)
        val malformedSequences = ArrayList<MalformedSequence>()
        // the decoder reports e.g. an encoded surrogate as several errors; adjacent ones are reported as one
        var currentRunCharIndex = -1
        val currentRunBytes = ByteArrayOutputStream()
        fun endCurrentRun() {
            if (currentRunCharIndex >= 0) {
                malformedSequences.add(MalformedSequence(currentRunCharIndex, currentRunBytes.toByteArray()))
                currentRunCharIndex = -1
                currentRunBytes.reset()
            }
        }

        while (true) {
            val coderResult = decoder.decode(input, chunk, true)
            if (chunk.position() > 0) {
                endCurrentRun()
            }
            text.append(chunk.flip())
            chunk.clear()

            if (coderResult.isError) {
                if (currentRunCharIndex < 0) {
                    currentRunCharIndex = text.length
                    text.append(REPLACEMENT_CHARACTER)
                }
                repeat(coderResult.length()) {
                    currentRunBytes.write(input.get().toInt())
                }
                continue
            }

            if (coderResult.isUnderflow) {
                break
            }
        }
        endCurrentRun()

        while (decoder.flush(chunk).isOverflow) {
            text.append(chunk.flip())
            chunk.clear()
        }
        text.append(chunk.flip())

        return Result(text.toString(), malformedSequences)
    }

    class Result(
        val text: String,
        /** sorted by [MalformedSequence.charIndex] */
        val malformedSequences: List<MalformedSequence>,
    )

    class MalformedSequence(
        /** where the one U+FFFD that replaces the sequence is in [Result.text] */
        val charIndex: Int,
        val bytes: ByteArray,
    )

    private companion object {
        const val CHUNK_SIZE = 8192
        const val REPLACEMENT_CHARACTER = '�'
    }
}
