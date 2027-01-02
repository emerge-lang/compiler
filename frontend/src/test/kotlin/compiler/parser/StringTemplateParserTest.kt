package compiler.compiler.parser

import compiler.ast.Expression
import compiler.ast.expression.BinaryExpression
import compiler.ast.expression.IdentifierExpression
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.StringLiteralExpression
import compiler.ast.expression.StringTemplateExpression
import compiler.compiler.negative.lexCode
import compiler.parser.grammar.dsl.astTransformation
import compiler.parser.grammar.dsl.sequence
import compiler.parser.grammar.rule.MatchingResult
import compiler.parser.grammar.rule.Rule
import compiler.parser.grammar.rule.matchAgainst
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.shouldBe
import io.kotest.matchers.types.shouldBeInstanceOf
import compiler.parser.grammar.Expression as ExpressionRule

class StringTemplateParserTest : FreeSpec({
    "plain literals keep their existing AST" {
        val expression = parseExpression("\"plain\"").shouldBeInstanceOf<StringLiteralExpression>()
        expression.content.content shouldBe "plain"
    }

    "templates contain alternating contents and interpolations" {
        val template = parseExpression("\"a\\{x} b\\{y + 1} c\"")
            .shouldBeInstanceOf<StringTemplateExpression>()

        template.contents.map { it.content } shouldBe listOf("a", " b", " c")
        template.interpolations.size shouldBe 2
        template.interpolations[0].expression.shouldBeInstanceOf<IdentifierExpression>()
            .identifier.value shouldBe "x"
        template.interpolations[1].expression.shouldBeInstanceOf<BinaryExpression>()
    }

    "an escaped backslash before a brace remains a plain literal" {
        val expression = parseExpression("\"\\\\{x}\"").shouldBeInstanceOf<StringLiteralExpression>()
        expression.content.content shouldBe "\\{x}"
    }

    "nested templates parse as expressions inside the outer hole" {
        val outer = parseExpression("\"\\{greet(\"inner \\{x}\")}\"")
            .shouldBeInstanceOf<StringTemplateExpression>()
        val invocation = outer.interpolations.single().expression.shouldBeInstanceOf<InvocationExpression>()

        invocation.argumentExpressions.single().shouldBeInstanceOf<StringTemplateExpression>()
    }

    "an empty interpolation is rejected" {
        matchExpression("\"\\{}\"").shouldBeInstanceOf<MatchingResult.Error>()
    }

    "an unterminated interpolation is rejected" {
        matchExpression("\"\\{x").shouldBeInstanceOf<MatchingResult.Error>()
    }
})

private val CompleteExpression: Rule<Expression> = sequence {
    ref(ExpressionRule)
    endOfInput()
}
    .astTransformation { it.next() as Expression }

private fun matchExpression(code: String): MatchingResult<Expression> {
    return matchAgainst(lexCode(code, addPackageDeclaration = false), CompleteExpression)
}

private fun parseExpression(code: String): Expression {
    val result = matchExpression(code)
    if (result is MatchingResult.Error) {
        throw AssertionError("Failed to parse expression: ${result.diagnostic}")
    }
    return (result as MatchingResult.Success).item
}
