package compiler.diagnostic

import compiler.lexer.Span

/** Used for all parser errors */
class ParsingErrorDiagnostic(message: String, location: Span) : Diagnostic(Severity.ERROR, message, location)