package compiler

import io.kotest.matchers.Matcher
import io.kotest.matchers.MatcherResult

fun haveLessElementsThan(n: Int): Matcher<Sequence<Any>> = object : Matcher<Sequence<Any>> {
    override fun test(value: Sequence<Any>): MatcherResult {
        val hasFewer = value.take(n).count() < n
        return object : MatcherResult {
            override fun failureMessage() = "has $n or more elements"
            override fun negatedFailureMessage() = "has less than $n elements"
            override fun passed() = hasFewer
        }
    }
}