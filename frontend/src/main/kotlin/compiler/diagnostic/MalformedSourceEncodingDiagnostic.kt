package compiler.diagnostic

import compiler.lexer.Span
import java.nio.charset.Charset

class MalformedSourceEncodingDiagnostic(
    val bytes: ByteArray,
    val charset: Charset,
    span: Span,
) : Diagnostic(
    Severity.ERROR,
    "The source file is not valid ${charset.name()}: cannot decode the bytes ${bytes.joinToString(" ") { "%02X".format(it) }}",
    span,
)
