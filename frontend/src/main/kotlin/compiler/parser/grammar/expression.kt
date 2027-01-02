package compiler.parser.grammar

import compiler.InternalCompilerError
import compiler.ast.AstAnnotationSet
import compiler.ast.AstBreakExpression
import compiler.ast.AstContinueExpression
import compiler.ast.AstSemanticOperator
import compiler.ast.AstThrowExpression
import compiler.ast.AstWhenExpression
import compiler.ast.Executable
import compiler.ast.IfExpression
import compiler.ast.ReturnExpression
import compiler.ast.Statement
import compiler.ast.TypeArgumentBundle
import compiler.ast.VariableDeclaration
import compiler.ast.expression.ArrayLiteralExpression
import compiler.ast.expression.AstCatchBlockExpression
import compiler.ast.expression.AstIndexedLengthExpression
import compiler.ast.expression.AstTryCatchExpression
import compiler.ast.expression.BooleanLiteralExpression
import compiler.ast.expression.IdentifierExpression
import compiler.ast.expression.NullLiteralExpression
import compiler.ast.expression.NumericLiteralExpression
import compiler.ast.expression.ParenthesisedExpression
import compiler.ast.expression.StringLiteralExpression
import compiler.ast.expression.StringTemplateExpression as AstStringTemplateExpression
import compiler.ast.type.AstTypeArgument
import compiler.ast.type.TypeReference
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.Keyword.CATCH
import compiler.lexer.Keyword.CONTINUE
import compiler.lexer.Keyword.ELSE
import compiler.lexer.Keyword.IF
import compiler.lexer.Keyword.TRY
import compiler.lexer.Keyword.WHEN
import compiler.lexer.KeywordToken
import compiler.lexer.NumericLiteralToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.StringInterpolationDelimiterToken
import compiler.lexer.StringLiteralContentToken
import compiler.parser.CastExpressionPostfix
import compiler.parser.ExpressionPostfix
import compiler.parser.IndexAccessExpressionPostfix
import compiler.parser.InstanceOfExpressionPostfix
import compiler.parser.InvocationExpressionPostfix
import compiler.parser.MemberAccessExpressionPostfix
import compiler.parser.NotNullExpressionPostfix
import compiler.parser.OperatorExpressionBuilder
import compiler.parser.PrefixedOperand
import compiler.parser.grammar.dsl.astTransformation
import compiler.parser.grammar.dsl.eitherOf
import compiler.parser.grammar.dsl.mapResult
import compiler.parser.grammar.dsl.sequence
import compiler.parser.grammar.rule.Rule
import compiler.ast.Expression as AstExpression

private val ExpressionBase: Rule<AstExpression> = eitherOf("expression without postfixes") {
    ref(ValueExpression)
    ref(ParanthesisedExpression)
    ref(ExecutionAbortingExpression)
    ref(IfExpression)
    ref(WhenExpression)
    ref(TryCatchExpression)
}
    .astTransformation { tokens -> tokens.next() as AstExpression }

private val PrefixOperator = eitherOf("prefix operator") {
    operator(Operator.MINUS)
    keyword(Keyword.NOT)
    // There is no unary plus because it is a noop on all builtin types. Allowing overloading wiht a non-noop behavior
    // would just cause confusion
}
    .astTransformation { tokens ->
        when (val operatorToken = tokens.next()!!) {
            is OperatorToken -> AstSemanticOperator(operatorToken)
            is KeywordToken -> AstSemanticOperator(operatorToken)
            else -> throw InternalCompilerError("Unsupported prefix operator token type $operatorToken")
        }
    }

private val ExpressionOperand = sequence("operand") {
    repeating {
        ref(PrefixOperator)
    }
    ref(ExpressionBase)
    repeating {
        ref(ExpressionPostfix)
    }
}
    .astTransformation { tokens ->
        val prefixOperators = ArrayList<AstSemanticOperator>()
        while (tokens.peek() is AstSemanticOperator) {
            prefixOperators.add(tokens.next() as AstSemanticOperator)
        }
        var operand = tokens.next() as AstExpression
        while (tokens.hasNext()) {
            operand = (tokens.next() as ExpressionPostfix<*>).modify(operand)
        }
        PrefixedOperand(prefixOperators, operand)
    }

val Expression: Rule<AstExpression> = sequence("expression") {
    ref(ExpressionOperand)
    repeating {
        ref(BinaryOperator)
        ref(ExpressionOperand)
    }
}
    .astTransformation { tokens ->
        val operands = arrayListOf(tokens.next() as PrefixedOperand)
        val infixOperators = ArrayList<AstSemanticOperator>()
        while (tokens.hasNext()) {
            infixOperators.add(tokens.next() as AstSemanticOperator)
            operands.add(tokens.next() as PrefixedOperand)
        }
        OperatorExpressionBuilder.buildOperatorExpression(operands, infixOperators)
    }

val StringLiteralExpression = sequence("string literal") {
    operator(Operator.STRING_DELIMITER)
    stringLiteralContent()
    operator(Operator.STRING_DELIMITER)
}
    .astTransformation { tokens ->
        val startDelimiter = tokens.next() as OperatorToken
        val content = tokens.next() as StringLiteralContentToken
        val endDelimiter = tokens.next() as OperatorToken

        StringLiteralExpression(startDelimiter, content, endDelimiter)
    }

private val StringInterpolation: Rule<AstStringTemplateExpression.Interpolation> = sequence("string interpolation") {
    stringInterpolationOpen()
    ref(Expression)
    stringInterpolationClose()
}
    .astTransformation { tokens ->
        val openingDelimiter = tokens.next() as StringInterpolationDelimiterToken
        val expression = tokens.next() as AstExpression
        val closingDelimiter = tokens.next() as StringInterpolationDelimiterToken
        AstStringTemplateExpression.Interpolation(openingDelimiter, expression, closingDelimiter)
    }

val StringTemplateExpression: Rule<AstStringTemplateExpression> = sequence("string template") {
    operator(Operator.STRING_DELIMITER)
    stringLiteralContent()
    repeatingAtLeastOnce {
        ref(StringInterpolation)
        stringLiteralContent()
    }
    operator(Operator.STRING_DELIMITER)
}
    .astTransformation { tokens ->
        val startingDelimiter = tokens.next() as OperatorToken
        val contents = mutableListOf(tokens.next() as StringLiteralContentToken)
        val interpolations = mutableListOf<AstStringTemplateExpression.Interpolation>()

        while (tokens.peek() is AstStringTemplateExpression.Interpolation) {
            interpolations.add(tokens.next() as AstStringTemplateExpression.Interpolation)
            contents.add(tokens.next() as StringLiteralContentToken)
        }

        val endingDelimiter = tokens.next() as OperatorToken
        AstStringTemplateExpression(startingDelimiter, contents, interpolations, endingDelimiter)
    }

val ArrayLiteralExpression = sequence("array literal") {
    operator(Operator.SBRACE_OPEN)
    optional {
        ref(Expression)
        repeating {
            operator(Operator.COMMA)
            ref(Expression)
        }
    }
    operator(Operator.SBRACE_CLOSE)
}
    .astTransformation { tokens ->
        val openingBracket = tokens.next() as OperatorToken
        val elements = mutableListOf<AstExpression>()
        var next = tokens.next()
        while (next is AstExpression) {
            elements.add(next)
            next = tokens.next()
            check(next is OperatorToken)
            if (next.operator == Operator.SBRACE_CLOSE) {
                break
            }
            check(next.operator == Operator.COMMA)
            next = tokens.next()
        }
        val closingBracket = next as OperatorToken

        ArrayLiteralExpression(
            openingBracket,
            elements,
            closingBracket,
        )
    }

val LiteralExpression = sequence("literal") {
    eitherOf {
        numericLiteral()
        ref(StringLiteralExpression)
        ref(StringTemplateExpression)
    }
}
    .astTransformation { tokens ->
        when (val valueToken = tokens.next()!!) {
            is NumericLiteralToken -> NumericLiteralExpression(valueToken)
            is StringLiteralExpression -> valueToken
            is AstStringTemplateExpression -> valueToken
            else -> throw InternalCompilerError("Unsupported literal value $valueToken")
        }
    }

val IdentifierExpression = sequence("identifier") {
    ref(Identifier)
}
    .astTransformation { tokens ->
        val identifier = tokens.next() as IdentifierToken
        when (identifier.value) {
            "true", "false" -> BooleanLiteralExpression(identifier.span, identifier.value == "true")
            "null" -> NullLiteralExpression(identifier.span)
            else -> IdentifierExpression(identifier)
        }
    }

val IndexedLengthExpression = sequence("length of indexed value") {
    operator(Operator.INDEXED_LENGTH)
}
    .astTransformation { tokens ->
        AstIndexedLengthExpression(tokens.next() as OperatorToken)
    }

val ValueExpression = eitherOf("value expression") {
    ref(LiteralExpression)
    ref(IdentifierExpression)
    ref(ArrayLiteralExpression)
    ref(IndexedLengthExpression)
}

val ParanthesisedExpression: Rule<AstExpression> = sequence("paranthesised expression") {
    operator(Operator.PARANT_OPEN)
    ref(Expression)
    operator(Operator.PARANT_CLOSE)
}
    .astTransformation { tokens ->
        val parantOpen = tokens.next()!! as OperatorToken
        val nested = tokens.next()!! as AstExpression

        ParenthesisedExpression(nested, parantOpen.span)
    }

val ExecutionAbortingExpression = eitherOf {
    ref(ReturnStatement)
    ref(ThrowStatement)
    ref(ContinueStatement)
    ref(BreakStatement)
}
    .astTransformation { tokens -> tokens.next() as AstExpression }

val ReturnStatement = sequence("return statement") {
    keyword(Keyword.RETURN)
    optional {
        ref(Expression)
    }
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        val expression = if (tokens.hasNext()) tokens.next()!! as AstExpression else null

        ReturnExpression(keyword, expression)
    }

val ThrowStatement = sequence("throw statement") {
    keyword(Keyword.THROW)
    ref(Expression)
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        val expression = tokens.next()!! as AstExpression

        AstThrowExpression(keyword, expression)
    }

val BreakStatement = sequence("break statement") {
    keyword(Keyword.BREAK)
}
    .astTransformation { tokens ->
        AstBreakExpression(tokens.next()!! as KeywordToken)
    }

val ContinueStatement = sequence("continue statement") {
    keyword(CONTINUE)
}
    .astTransformation { tokens ->
        AstContinueExpression(tokens.next()!! as KeywordToken)
    }

val BracedCodeOrSingleStatement = eitherOf("curly braced code or single statement") {
    ref(CurlyBracedCodeChunk)
    ref(Expression)
}
    .astTransformation { tokens ->
        tokens.next() as Statement
    }

val IfExpression = sequence("if-expression") {
    keyword(IF)
    ref(Expression)

    ref(BracedCodeOrSingleStatement)

    optional {
        keyword(ELSE)
        ref(BracedCodeOrSingleStatement)
    }
}
    .astTransformation { tokens ->
        val ifKeyword = tokens.next() as KeywordToken

        @Suppress("UNCHECKED_CAST")
        val condition = tokens.next() as AstExpression
        val thenCode: Executable = tokens.next() as Executable
        val elseCode: Executable? = if (tokens.hasNext()) {
            // skip ELSE keyword
            tokens.next()
            tokens.next() as Executable
        } else {
            null
        }

        IfExpression(
            ifKeyword.span .. (elseCode?.span ?: thenCode.span),
            ifKeyword,
            condition,
            thenCode,
            elseCode
        )
    }

val WhenBranch = sequence("when branch") {
    eitherOf {
        ref(ExpressionPostfixInstanceOf)
        // needs to be before binary op, so when x { -2 -> ... } gets parsed as "x == -2" instead of "x - 2"
        ref(Expression)
        sequence {
            ref(BinaryOperator)
            ref(Expression)
        }
    }
    operator(Operator.RETURNS)
    ref(BracedCodeOrSingleStatement)
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        var next = tokens.next()
        val condition = when (next) {
            is InstanceOfExpressionPostfix -> {
                val value = next
                next = tokens.next()
                AstWhenExpression.Branch.Condition.InstanceOf(value)
            }
            is AstSemanticOperator -> {
                val operator = next
                val value = tokens.next()!! as AstExpression
                next = tokens.next()
                AstWhenExpression.Branch.Condition.Binary(operator, value)
            }
            else -> {
                check(next is AstExpression)
                val value = next
                next = tokens.next()
                AstWhenExpression.Branch.Condition.Value(value)
            }
        }

        val arrow = next as OperatorToken
        next = tokens.next()!!
        val code = next as Executable

        AstWhenExpression.Branch(condition, arrow, code)
    }

val WhenElseBranch = sequence("else branch") {
    keyword(ELSE)
    operator(Operator.RETURNS)
    ref(BracedCodeOrSingleStatement)
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        val elseKeyword = tokens.next() as KeywordToken
        tokens.next() // skip arrow
        val code = tokens.next() as Executable

        AstWhenExpression.ElseBranch(elseKeyword, code)
    }

val WhenSubjectDeclaration = sequence("when subject declaration") {
    ref(Identifier)
    optional {
        operator(Operator.COLON)
        ref(Type)
    }
    operator(Operator.ASSIGNMENT)
    ref(Expression)
}
    .astTransformation { tokens ->
        val name = tokens.next() as IdentifierToken
        val type = if (tokens.peek() == OperatorToken(Operator.COLON)) {
            tokens.next() // skip COLON
            tokens.next() as TypeReference
        } else {
            null
        }
        tokens.next() // skip ASSIGNMENT
        val initializer = tokens.next() as AstExpression

        VariableDeclaration(
            declaredAt = name.span,
            annotations = AstAnnotationSet.EMPTY,
            visibility = null,
            varToken = null,
            ownership = null,
            name = name,
            type = type,
            initializerExpression = initializer,
        )
    }

val WhenExpression = sequence("when-expression") {
    keyword(WHEN)
    optional {
        eitherOf {
            ref(WhenSubjectDeclaration)
            ref(Expression)
        }
    }
    operator(Operator.CBRACE_OPEN)
    repeating {
        ref(WhenBranch)
    }
    optional {
        ref(WhenElseBranch)
    }
    operator(Operator.CBRACE_CLOSE)
}
    .astTransformation { tokens ->
        val whenKeyword = tokens.next() as KeywordToken
        var subjectDeclaration: VariableDeclaration? = null
        var subject: AstExpression? = null
        when (val subjectOrCbraceOpen = tokens.next()) {
            is VariableDeclaration -> {
                subjectDeclaration = subjectOrCbraceOpen
                subject = subjectOrCbraceOpen.initializerExpression
                tokens.next() // skip CBRACE_OPEN
            }
            is AstExpression -> {
                subject = subjectOrCbraceOpen
                tokens.next() // skip CBRACE_OPEN
            }
            else -> {
                // no subject, this was CBRACE_OPEN
            }
        }

        val branches = ArrayList<AstWhenExpression.Branch>()
        while (tokens.peek() is AstWhenExpression.Branch) {
            branches.add(tokens.next() as AstWhenExpression.Branch)
        }
        val elseBranch = if (tokens.peek() is AstWhenExpression.ElseBranch) {
            tokens.next() as AstWhenExpression.ElseBranch
        } else {
            null
        }
        val cbraceClose = tokens.next() as OperatorToken

        AstWhenExpression(
            whenKeyword.span .. cbraceClose.span,
            whenKeyword,
            subject,
            subjectDeclaration,
            branches,
            elseBranch,
        )
    }

val TryCatchExpression = sequence("try-catch expression") {
    keyword(TRY)
    ref(BracedCodeOrSingleStatement)

    keyword(CATCH)
    ref(Identifier)
    ref(BracedCodeOrSingleStatement)
}
    .astTransformation { tokens ->
        val tryKeyword = tokens.next() as KeywordToken
        val fallibleCode = tokens.next() as Executable
        val catchKeyword = tokens.next() as KeywordToken
        val throwableNameToken = tokens.next() as IdentifierToken
        val catchCode = tokens.next() as Executable

        AstTryCatchExpression(
            tryKeyword.span .. catchCode.span,
            fallibleCode,
            AstCatchBlockExpression(
                catchKeyword.span .. catchCode.span,
                throwableNameToken,
                catchCode,
            ),
        )
    }

val ExpressionPostfixNotNull = sequence("not null assertion") {
    operator(Operator.NOTNULL)
}
    .astTransformation { NotNullExpressionPostfix(it.next()!! as OperatorToken) }

val InvocationTypeArguments = sequence {
    /* this is the turbofish, stolen from Rust. Without the two COLONs, this source has two valid parse trees:
    A<Int>(false)

    Option 1:
    Binary(A, <, Binary(Int, >, Parenthesized(false)))

    Option 2:
    Invocation(name=A, typeArgs=[Int], args=[false])
    */
    operator(Operator.COLON)
    operator(Operator.COLON)
    ref(BracedTypeArguments)
}
    .astTransformation { tokens ->
        tokens.next()
        tokens.next()
        tokens.next() as TypeArgumentBundle
    }

val ExpressionPostfixInvocation = sequence("function invocation") {
    optional {
        ref(InvocationTypeArguments)
    }
    operator(Operator.PARANT_OPEN)

    optional {
        ref(Expression)

        repeating {
            operator(Operator.COMMA)
            ref(Expression)
        }
    }

    operator(Operator.PARANT_CLOSE)
}
    .astTransformation { tokens ->
        val typeArguments: List<AstTypeArgument>?
        val next = tokens.next()!!
        if (next is TypeArgumentBundle) {
            typeArguments = next.arguments
            // skip PARANT_OPEN
            tokens.next() as OperatorToken
        } else {
            typeArguments = null
            // skip PARANT_OPEN
            next as OperatorToken
        }

        val valueArguments = mutableListOf<AstExpression>()
        var lastToken: OperatorToken? = null
        while (tokens.peek() is AstExpression) {
            valueArguments.add(tokens.next()!! as AstExpression)

            // skip COMMA or PARANT_CLOSE
            lastToken = tokens.next() as OperatorToken
        }
        if (tokens.hasNext()) {
            // PARANT_CLOSE in case of 0 arguments
            lastToken = tokens.next() as OperatorToken
        }

        InvocationExpressionPostfix(typeArguments, valueArguments, lastToken!!)
    }

val ExpressionPostfixMemberAccess = sequence("member access") {
    eitherOf(Operator.DOT, Operator.SAFEDOT)
    ref(Identifier)
}
    .astTransformation { tokens ->
        val accessOperator = tokens.next() as OperatorToken
        val memberNameToken = tokens.next() as IdentifierToken
        MemberAccessExpressionPostfix(accessOperator, memberNameToken)
    }

val ExpressionPostfixIndexAccess = sequence("index") {
    operator(Operator.SBRACE_OPEN)
    ref(Expression)
    operator(Operator.SBRACE_CLOSE)
}
    .astTransformation { tokens ->
        val sBraceOpen = tokens.next() as OperatorToken
        val indexValue = tokens.next() as AstExpression
        val sBraceClose = tokens.next() as OperatorToken
        IndexAccessExpressionPostfix(sBraceOpen, indexValue, sBraceClose)
    }

val ExpressionPostfixCast = sequence("cast") {
    keyword(Keyword.AS)
    optional {
        operator(Operator.QUESTION_MARK)
    }
    ref(Type)
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        val next = tokens.next()
        val isSafe: Boolean
        val toType: TypeReference
        if (next is OperatorToken && next.operator == Operator.QUESTION_MARK) {
            isSafe = true
            toType = tokens.next()!! as TypeReference
        } else {
            isSafe = false
            toType = next as TypeReference
        }
        CastExpressionPostfix(keyword, isSafe, toType)
    }

val ExpressionPostfixInstanceOf = sequence("instance-of") {
    keyword(Keyword.INSTANCEOF)
    ref(Type)
}
    .astTransformation { tokens ->
        val operator = tokens.next()!! as KeywordToken
        val typeToCheck = tokens.next()!! as TypeReference
        InstanceOfExpressionPostfix(operator, typeToCheck)
    }

val BinaryOperator = eitherOf {
    // Arithmetic
    operator(Operator.PLUS)
    operator(Operator.MINUS)
    operator(Operator.TIMES)
    operator(Operator.DIVIDE)

    // Comparison
    operator(Operator.EQUALS)
    operator(Operator.NOT_EQUALS)
    operator(Operator.GREATER_THAN)
    operator(Operator.LESS_THAN)
    operator(Operator.GREATER_THAN_OR_EQUALS)
    operator(Operator.LESS_THAN_OR_EQUALS)

    // Bitwise
    operator(Operator.AMPERSAND)
    operator(Operator.PIPE)

    // Logic
    keyword(Keyword.AND)
    keyword(Keyword.OR)
    keyword(Keyword.XOR)

    // MISC
    operator(Operator.NULL_COALESCE)
    operator(Operator.RANGE_UNTIL)
    operator(Operator.RANGE_UP_TO)
    keyword(Keyword.IN)
}
    .astTransformation { tokens ->
        when (val element = tokens.next()!!) {
            is OperatorToken -> AstSemanticOperator(element)
            is KeywordToken -> AstSemanticOperator(element)
            else -> throw InternalCompilerError("Unsupported binary operator token $element")
        }
    }

val ExpressionPostfix = eitherOf {
    ref(ExpressionPostfixNotNull)
    ref(ExpressionPostfixInvocation)
    ref(ExpressionPostfixMemberAccess)
    ref(ExpressionPostfixIndexAccess)
    ref(ExpressionPostfixCast)
    ref(ExpressionPostfixInstanceOf)
}
    .mapResult { it as ExpressionPostfix<AstExpression> }