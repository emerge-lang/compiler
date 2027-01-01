package compiler.diagnostic

class ReportingException(val diagnostic: Diagnostic) : Exception("${diagnostic.message} in ${diagnostic.span.fileLineColumnText}")