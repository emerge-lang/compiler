package compiler.binding

import compiler.ast.AstAnnotatedStatement
import compiler.ast.Expression
import compiler.ast.Statement
import compiler.binding.expression.BoundExpression
import compiler.diagnostic.Diagnosis
import compiler.diagnostic.DiagnosticSuppression
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * A statement with annotations written in front of it, see [AstAnnotatedStatement]. Everything is delegated to
 * the [inner] statement, except for the semantic analysis which also covers the [annotations] and applies
 * suppressions (`#[Suppress(...)]`) to the findings of the [inner] statement.
 */
class BoundAnnotatedStatement(
    val astNode: AstAnnotatedStatement,
    val annotations: BoundAnnotationSet,
    val inner: BoundStatement<*>,
) : BoundStatement<Statement> by inner, AnnotationSubject {
    private val analysis = AnnotatedStatementAnalysis(annotations, inner)
    override val annotationTarget get() = EmergeConstants.CoreModule.Annotations.STATEMENT_TARGET
    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase1(diagnosis)
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase2(diagnosis)
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase3(diagnosis)
}

/**
 * Like [BoundAnnotatedStatement], for statements that are expressions; so that e.g. the value of the last statement
 * of a code chunk remains usable.
 */
class BoundAnnotatedExpression(
    val astNode: AstAnnotatedStatement,
    val annotations: BoundAnnotationSet,
    val inner: BoundExpression<*>,
) : BoundExpression<Expression> by inner, AnnotationSubject {
    private val analysis = AnnotatedStatementAnalysis(annotations, inner)
    override val annotationTarget get() = EmergeConstants.CoreModule.Annotations.STATEMENT_TARGET
    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase1(diagnosis)
    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase2(diagnosis)
    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) = analysis.semanticAnalysisPhase3(diagnosis)
}

private class AnnotatedStatementAnalysis(
    private val annotations: BoundAnnotationSet,
    private val statement: SemanticallyAnalyzable,
) : SemanticallyAnalyzable {
    private val seanHelper = SeanHelper()
    private val suppression = DiagnosticSuppression()

    override fun semanticAnalysisPhase1(diagnosis: Diagnosis) {
        seanHelper.phase1(diagnosis) {
            annotations.semanticAnalysisPhase1(diagnosis)
            statement.semanticAnalysisPhase1(suppression.wrap(diagnosis))
        }
    }

    override fun semanticAnalysisPhase2(diagnosis: Diagnosis) {
        seanHelper.phase2(diagnosis) {
            annotations.semanticAnalysisPhase2(diagnosis)
            // the suppressions only need the annotations to have completed phase 2
            suppression.setSuppressedTypesAndDrain(annotations.suppressedDiagnosticTypes)
            statement.semanticAnalysisPhase2(suppression.wrap(diagnosis))
        }
    }

    override fun semanticAnalysisPhase3(diagnosis: Diagnosis) {
        seanHelper.phase3(diagnosis, runIfErrorsPreviously = true) {
            annotations.semanticAnalysisPhase3(diagnosis)
            statement.semanticAnalysisPhase3(suppression.wrap(diagnosis))
        }
    }
}
