package compiler.diagnostic

import compiler.ast.AstAnnotation
import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * The compiler reads the arguments of some annotations itself, e.g. `Suppress`. For that, they must be written in
 * a fixed form, see [expectedForm].
 */
class AnnotationNotInterpretableDiagnostic(
    val annotation: AstAnnotation,
    val annotationType: CanonicalElementName.BaseType,
    val expectedForm: String,
) : Diagnostic(
    Severity.ERROR,
    "The compiler interprets annotations of type $annotationType; write it as $expectedForm",
    annotation.span,
)
