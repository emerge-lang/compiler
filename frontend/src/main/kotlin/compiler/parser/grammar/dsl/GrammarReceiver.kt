package compiler.parser.grammar.dsl

import compiler.lexer.*
import compiler.parser.grammar.rule.*

typealias Grammar = GrammarReceiver.() -> Unit

/**
 * Objects implementing this interface receive invocations that describe properties of the rule. The object
 * can then decide what to do based on those invocations (e.g. match the described rules against a token stream
 * or dynamically build a description text)
 */
abstract class GrammarReceiver {
    abstract fun ref(rule: Rule<*>)

    fun tokenEqualTo(equalTo: Token) {
        ref(TokenEqualToRule(equalTo))
    }

    fun sequence(grammar: Grammar) {
        ref(sequence(null, grammar))
    }

    fun eitherOf(grammar: Grammar) {
        ref(eitherOf(null, grammar))
    }

    fun eitherOf(vararg operators: Operator) {
        eitherOf {
            for (op in operators) {
                operator(op)
            }
        }
    }

    fun repeating(grammar: Grammar) {
        ref(RepeatingRule(sequence(null, grammar), false, UInt.MAX_VALUE))
    }

    fun repeatingAtLeastOnce(grammar: Grammar) {
        ref(RepeatingRule(sequence(null, grammar), true, UInt.MAX_VALUE))
    }

    fun delimitedIdentifierContent() {
        ref(DelimitedIdentifierContentRule)
    }

    fun numericLiteral() {
        ref(NumericLiteralRule)
    }

    fun stringLiteralContent() {
        ref(StringLiteralContentRule)
    }

    fun stringInterpolationOpen() {
        ref(StringInterpolationOpenRule)
    }

    fun stringInterpolationClose() {
        ref(StringInterpolationCloseRule)
    }

    fun optional(grammar: Grammar) {
        ref(RepeatingRule(sequence(null, grammar), false, 1u))
    }

    fun keyword(keyword: Keyword) {
        tokenEqualTo(KeywordToken(keyword))
    }

    fun operator(operator: Operator) {
        tokenEqualTo(OperatorToken(operator))
    }

    fun endOfInput() {
        ref(EndOfInputRule)
    }
}

class RuleCollectingGrammarReceiver private constructor() : GrammarReceiver() {
    private val rules = mutableListOf<Rule<*>>()

    override fun ref(rule: Rule<*>) {
        rules.add(rule)
    }


    companion object {
        /**
         * Runs the given [grammar] to discover all its rules. If it produces only a single rule and [optimizeSingleRule],
         * that rule is returned directly. If it produces more than once, the list of rules is passed through
         * [combinedBuilder] so you can get a [SequenceRule] or [EitherOfRule], depending on context.
         */
        fun collect(grammar: Grammar, combinedBuilder: (List<Rule<*>>) -> Rule<*>, optimizeSingleRule: Boolean = true): Rule<*> {
            val collector = RuleCollectingGrammarReceiver()
            collector.grammar()
            if (optimizeSingleRule && collector.rules.size == 1) {
                return collector.rules.single()
            }

            return combinedBuilder(collector.rules)
        }
    }
}