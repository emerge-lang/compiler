package compiler.ast.expression

import compiler.ast.AstAnnotationSet
import compiler.ast.AstCodeChunk
import compiler.ast.Expression
import compiler.ast.Statement
import compiler.ast.Statement.Companion.chain
import compiler.ast.VariableDeclaration
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.NamedTypeReference
import compiler.ast.type.TypeMutability
import compiler.binding.BoundCodeChunk
import compiler.binding.context.ExecutionScopedCTContext
import compiler.binding.context.MutableExecutionScopedCTContext
import compiler.binding.expression.BoundExpression
import compiler.binding.expression.BoundInvocationExpression
import compiler.binding.expression.BoundStringTemplateExpression
import compiler.binding.type.BoundTypeReference
import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import compiler.lexer.StringInterpolationDelimiterToken
import compiler.lexer.StringLiteralContentToken
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

class StringTemplateExpression(
    val startingDelimiter: OperatorToken,
    val contents: List<StringLiteralContentToken>,
    val interpolations: List<Interpolation>,
    val endingDelimiter: OperatorToken,
) : Expression {
    data class Interpolation(
        val openingDelimiter: StringInterpolationDelimiterToken,
        val expression: Expression,
        val closingDelimiter: StringInterpolationDelimiterToken,
    )

    init {
        require(interpolations.isNotEmpty())
        require(contents.size == interpolations.size + 1)
    }

    override val span: Span = startingDelimiter.span .. endingDelimiter.span

    override fun bindTo(context: ExecutionScopedCTContext): BoundExpression<*> {
        val generatedSpan = startingDelimiter.span.deriveGenerated()
        val scope = MutableExecutionScopedCTContext.deriveNewScopeFrom(context)
        val streamName = IdentifierToken(scope.findInternalVariableName("stringTemplateStream"), generatedSpan)

        fun stream() = IdentifierExpression(streamName)

        fun absoluteTypeReceiver(typeName: CanonicalElementName.BaseType) = IdentifierExpression(
            IdentifierToken(typeName.simpleName, generatedSpan),
            AstAbsoluteTypeReference(typeName, span = generatedSpan),
        )

        fun invocation(
            receiver: Expression,
            functionName: String,
            arguments: List<Expression>,
            invocationSpan: Span,
        ) = InvocationExpression(
            MemberAccessExpression(
                receiver,
                OperatorToken(Operator.DOT, invocationSpan),
                IdentifierToken(functionName, invocationSpan),
            ),
            null,
            arguments,
            invocationSpan,
        )

        val statements = mutableListOf<Statement>(
            VariableDeclaration(
                declaredAt = generatedSpan,
                annotations = AstAnnotationSet.EMPTY,
                visibility = null,
                varToken = null,
                ownership = null,
                name = streamName,
                type = NamedTypeReference(
                    BoundTypeReference.NAME_REQUESTING_TYPE_INFERENCE,
                    mutability = TypeMutability.MUTABLE,
                    span = generatedSpan,
                ),
                initializerExpression = invocation(
                    absoluteTypeReceiver(EmergeConstants.StdModule.IN_MEMORY_PRINT_STREAM_TYPE_NAME),
                    "new",
                    emptyList(),
                    generatedSpan,
                ),
            ),
        )

        fun addLiteralChunk(content: StringLiteralContentToken) {
            if (content.content.isEmpty()) {
                return
            }

            val literalSpan = content.span.deriveGenerated()
            val literal = StringLiteralExpression(
                OperatorToken(Operator.STRING_DELIMITER, literalSpan),
                content,
                OperatorToken(Operator.STRING_DELIMITER, literalSpan),
            )
            statements.add(invocation(stream(), "put", listOf(literal), literalSpan))
        }

        val interpolationInvocations = mutableListOf<InvocationExpression>()
        for (index in interpolations.indices) {
            addLiteralChunk(contents[index])

            val interpolation = interpolations[index]
            val interpolationSpan = (interpolation.openingDelimiter.span .. interpolation.closingDelimiter.span)
                .deriveGenerated()
            val printInvocation = invocation(
                interpolation.expression,
                "printTo",
                listOf(stream()),
                interpolationSpan,
            )
            interpolationInvocations.add(printInvocation)
            statements.add(printInvocation)
        }
        addLiteralChunk(contents.last())

        val bytes = invocation(stream(), "copyToByteArray", emptyList(), generatedSpan)
        statements.add(invocation(
            absoluteTypeReceiver(EmergeConstants.CoreModule.STRING_TYPE_NAME),
            "fromUtf8",
            listOf(bytes),
            generatedSpan,
        ))

        val boundStatements = statements.chain(scope).toList()
        val boundInterpolationInvocations = interpolationInvocations.map { invocation ->
            boundStatements.first { it.declaration === invocation } as BoundInvocationExpression
        }
        val desugared = BoundCodeChunk(
            scope,
            AstCodeChunk(statements, span.deriveGenerated()),
            boundStatements,
        )

        return BoundStringTemplateExpression(
            context,
            this,
            desugared,
            boundInterpolationInvocations,
        )
    }
}
