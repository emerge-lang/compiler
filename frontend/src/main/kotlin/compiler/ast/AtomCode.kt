package compiler.ast

import compiler.ast.expression.AstIdentityComparison
import compiler.ast.expression.IdentifierExpression
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.binding.BoundParameterList
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * The code the compiler adds to an `atom`: the supertype `emerge.core.atoms.Atom`, and its `equals`, which compares
 * by identity:
 *
 * ```
 * override nothrow operator fn equals(self, borrow other: read Any?) -> Bool = <self is the same object as other>
 * ```
 *
 * An atom that declares an `equals` itself gets no generated one; that is an error, reported by
 * [compiler.binding.basetype.BoundBaseType].
 */
class AtomCode private constructor(
    private val atomDeclaration: BaseTypeDeclaration,
) : SynthesizedBaseTypeCode {
    private val span: Span = atomDeclaration.declarationKeyword.span.deriveGenerated()

    override val supertypes: List<AstSimpleTypeReference> = listOf(
        AstAbsoluteTypeReference(EmergeConstants.CoreModule.ATOM_TYPE_NAME, span = span),
    )

    override val memberFunctions: List<BaseTypeMemberFunctionDeclaration> by lazy {
        if (declaresEquals(atomDeclaration)) emptyList() else listOf(equalsFunction())
    }

    private fun equalsFunction(): BaseTypeMemberFunctionDeclaration {
        val selfParameter = VariableDeclaration(
            declaredAt = span,
            annotations = AstAnnotationSet.EMPTY,
            visibility = null,
            varToken = null,
            ownership = null,
            name = IdentifierToken(BoundParameterList.RECEIVER_PARAMETER_NAME, span),
            type = null,
            initializerExpression = null,
        )
        val otherParameter = VariableDeclaration(
            declaredAt = span,
            annotations = AstAnnotationSet.EMPTY,
            visibility = null,
            varToken = null,
            ownership = Pair(VariableOwnership.BORROWED, KeywordToken(Keyword.BORROW, span = span)),
            name = IdentifierToken("other", span),
            type = AstAbsoluteTypeReference(
                ANY_TYPE_NAME,
                nullability = TypeReference.Nullability.NULLABLE,
                mutability = TypeMutability.READONLY,
                span = span,
            ),
            initializerExpression = null,
        )

        return BaseTypeMemberFunctionDeclaration(FunctionDeclaration(
            annotations = AstAnnotationSet.EMPTY,
            declarationKeyword = KeywordToken(Keyword.FUNCTION, span = span),
            // as visible as the atom, like its default constructor
            attributes = listOfNotNull(
                atomDeclaration.visibility,
                AstFunctionAttribute.Override(KeywordToken(Keyword.OVERRIDE, span = span)),
                AstFunctionAttribute.Nothrow(KeywordToken(Keyword.NOTHROW, span = span)),
                AstFunctionAttribute.Operator(KeywordToken(Keyword.OPERATOR, span = span)),
            ),
            name = IdentifierToken(EQUALS_FUNCTION_NAME, span),
            typeParameters = emptyList(),
            parameters = ParameterList(listOf(selfParameter, otherParameter)),
            parsedReturnType = AstAbsoluteTypeReference(EmergeConstants.CoreModule.BOOL_TYPE_NAME, span = span),
            body = FunctionDeclaration.Body.SingleExpression(
                OperatorToken(Operator.ASSIGNMENT, span),
                AstIdentityComparison(
                    span,
                    IdentifierExpression(IdentifierToken(selfParameter.name.value, span)),
                    IdentifierExpression(IdentifierToken(otherParameter.name.value, span)),
                ),
            ),
        ))
    }

    companion object : SynthesizedBaseTypeCode.Provider {
        const val EQUALS_FUNCTION_NAME = "equals"
        private val ANY_TYPE_NAME = CanonicalElementName.BaseType(EmergeConstants.CoreModule.NAME, "Any")

        override fun synthesizeFor(declaration: BaseTypeDeclaration, canonicalName: CanonicalElementName.BaseType): AtomCode? {
            return if (declaration.isAtom) AtomCode(declaration) else null
        }

        /** whether [declaration] declares a member function named `equals`; decided on the syntax alone */
        fun declaresEquals(declaration: BaseTypeDeclaration): Boolean = declaration.entryDeclarations.any {
            it is BaseTypeMemberFunctionDeclaration && it.name.value == EQUALS_FUNCTION_NAME
        }
    }
}
