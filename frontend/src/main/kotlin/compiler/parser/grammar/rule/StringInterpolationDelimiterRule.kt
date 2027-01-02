package compiler.parser.grammar.rule

import compiler.lexer.StringInterpolationDelimiter
import compiler.lexer.StringInterpolationDelimiterToken

object StringInterpolationOpenRule : SingleTokenRule<StringInterpolationDelimiterToken>(
    "string interpolation opening delimiter",
    { token ->
        (token as? StringInterpolationDelimiterToken)?.takeIf { it.delimiter == StringInterpolationDelimiter.OPEN }
    },
)

object StringInterpolationCloseRule : SingleTokenRule<StringInterpolationDelimiterToken>(
    "string interpolation closing delimiter",
    { token ->
        (token as? StringInterpolationDelimiterToken)?.takeIf { it.delimiter == StringInterpolationDelimiter.CLOSE }
    },
)
