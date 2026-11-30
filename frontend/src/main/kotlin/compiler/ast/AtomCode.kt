package compiler.ast

import compiler.ast.expression.AstIdentityComparison
import compiler.ast.expression.IdentifierExpression
import compiler.ast.expression.InvocationExpression
import compiler.ast.expression.MemberAccessExpression
import compiler.ast.expression.NumericLiteralExpression
import compiler.ast.type.AstAbsoluteTypeReference
import compiler.ast.type.AstSimpleTypeReference
import compiler.ast.type.AstWildcardTypeArgument
import compiler.ast.type.TypeMutability
import compiler.ast.type.TypeReference
import compiler.ast.type.TypeVariance
import compiler.binding.BoundParameterList
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.NumericLiteralToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.lexer.Span
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * The code the compiler adds to an `atom`: the supertype `emerge.core.atoms.Atom` and the implementations of its
 * functions:
 *
 * ```
 * override nothrow operator fn equals(self, borrow other: read Any?) -> Bool = <self is the same object as other>
 * override fn hashInto(self, borrow state: mut HashState<*>) {
 *     state.addRaw(<hashOfSimpleName(the name of the atom)>)
 * }
 * ```
 *
 * An atom that declares an `equals` itself gets no generated one; that is an error, reported by
 * [compiler.binding.basetype.BoundBaseType]. An atom may declare its own `hashInto`, which replaces the generated
 * one: any hash is consistent with equality by identity.
 */
class AtomCode private constructor(
    private val atomDeclaration: BaseTypeDeclaration,
) : SynthesizedBaseTypeCode {
    private val span: Span = atomDeclaration.declarationKeyword.span.deriveGenerated()

    override val supertypes: List<AstSimpleTypeReference> = listOf(
        AstAbsoluteTypeReference(EmergeConstants.CoreModule.ATOM_TYPE_NAME, span = span),
    )

    override val memberFunctions: List<BaseTypeMemberFunctionDeclaration> by lazy {
        listOfNotNull(
            equalsFunction().takeUnless { declares(atomDeclaration, EQUALS_FUNCTION_NAME) },
            hashIntoFunction().takeUnless { declares(atomDeclaration, HASH_INTO_FUNCTION_NAME) },
        )
    }

    private fun equalsFunction(): BaseTypeMemberFunctionDeclaration {
        val otherParameter = borrowedParameter(
            "other",
            AstAbsoluteTypeReference(
                ANY_TYPE_NAME,
                nullability = TypeReference.Nullability.NULLABLE,
                mutability = TypeMutability.READONLY,
                span = span,
            ),
        )

        return memberFunction(
            name = EQUALS_FUNCTION_NAME,
            additionalAttributes = listOf(
                AstFunctionAttribute.Nothrow(KeywordToken(Keyword.NOTHROW, span = span)),
                AstFunctionAttribute.Operator(KeywordToken(Keyword.OPERATOR, span = span)),
            ),
            parameter = otherParameter,
            returnType = AstAbsoluteTypeReference(EmergeConstants.CoreModule.BOOL_TYPE_NAME, span = span),
            body = AstIdentityComparison(
                span,
                IdentifierExpression(IdentifierToken(BoundParameterList.RECEIVER_PARAMETER_NAME, span)),
                IdentifierExpression(IdentifierToken(otherParameter.name.value, span)),
            ),
        )
    }

    private fun hashIntoFunction(): BaseTypeMemberFunctionDeclaration {
        val stateParameter = borrowedParameter(
            "state",
            AstAbsoluteTypeReference(
                HASH_STATE_TYPE_NAME,
                arguments = listOf(AstWildcardTypeArgument(TypeVariance.UNSPECIFIED, span)),
                mutability = TypeMutability.MUTABLE,
                span = span,
            ),
        )

        return memberFunction(
            name = HASH_INTO_FUNCTION_NAME,
            additionalAttributes = emptyList(),
            parameter = stateParameter,
            returnType = null,
            body = InvocationExpression(
                MemberAccessExpression(
                    IdentifierExpression(IdentifierToken(stateParameter.name.value, span)),
                    OperatorToken(Operator.DOT, span),
                    IdentifierToken("addRaw", span),
                ),
                null,
                listOf(NumericLiteralExpression(NumericLiteralToken(span, hashOfSimpleName(atomDeclaration.name.value).toString()))),
                span,
            ),
        )
    }

    private fun borrowedParameter(name: String, type: TypeReference) = VariableDeclaration(
        declaredAt = span,
        annotations = AstAnnotationSet.EMPTY,
        visibility = null,
        varToken = null,
        ownership = Pair(VariableOwnership.BORROWED, KeywordToken(Keyword.BORROW, span = span)),
        name = IdentifierToken(name, span),
        type = type,
        initializerExpression = null,
    )

    /**
     * `<visibility of the atom> override <additionalAttributes> fn <name>(self, <parameter>) -> <returnType> = <body>`;
     * as visible as the atom, like its default constructor
     */
    private fun memberFunction(
        name: String,
        additionalAttributes: List<AstFunctionAttribute>,
        parameter: VariableDeclaration,
        returnType: TypeReference?,
        body: compiler.ast.Expression,
    ): BaseTypeMemberFunctionDeclaration {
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

        return BaseTypeMemberFunctionDeclaration(FunctionDeclaration(
            annotations = AstAnnotationSet.EMPTY,
            declarationKeyword = KeywordToken(Keyword.FUNCTION, span = span),
            attributes = listOfNotNull(
                atomDeclaration.visibility,
                AstFunctionAttribute.Override(KeywordToken(Keyword.OVERRIDE, span = span)),
            ) + additionalAttributes,
            name = IdentifierToken(name, span),
            typeParameters = emptyList(),
            parameters = ParameterList(listOf(selfParameter, parameter)),
            parsedReturnType = returnType,
            body = FunctionDeclaration.Body.SingleExpression(OperatorToken(Operator.ASSIGNMENT, span), body),
        ))
    }

    companion object : SynthesizedBaseTypeCode.Provider {
        const val EQUALS_FUNCTION_NAME = "equals"
        const val HASH_INTO_FUNCTION_NAME = "hashInto"
        private val ANY_TYPE_NAME = CanonicalElementName.BaseType(EmergeConstants.CoreModule.NAME, "Any")
        private val HASH_STATE_TYPE_NAME = CanonicalElementName.BaseType(EmergeConstants.CoreModule.NAME + "hash", "HashState")

        override fun synthesizeFor(declaration: BaseTypeDeclaration, canonicalName: CanonicalElementName.BaseType): AtomCode? {
            return if (declaration.isAtom) AtomCode(declaration) else null
        }

        /** whether [declaration] declares a member function named [name]; decided on the syntax alone */
        fun declares(declaration: BaseTypeDeclaration, name: String): Boolean = declaration.entryDeclarations.any {
            it is BaseTypeMemberFunctionDeclaration && it.name.value == name
        }

        /**
         * The hash of an atom: the polynomial rolling hash of [simpleName], as `String.hashInto` feeds it into the
         * state of `PolynomialRollingHash.default()` (starting at 1, factor 59: each code point, then the number of
         * code points), computed in 32 bits. 32 bits because that is what a `UWord` holds on every target; on a
         * 64-bit target, it is the lower half of what the stdlib computes for the same string.
         *
         * Must never change: the hash of an atom stays the same across compilations, and so does the iteration order
         * of hash maps with atom keys.
         */
        fun hashOfSimpleName(simpleName: String): UInt {
            var hash = 1u
            var nCodePoints = 0u
            simpleName.codePoints().forEach { codePoint ->
                hash = hash * 59u + codePoint.toUInt()
                nCodePoints++
            }
            return hash * 59u + nCodePoints
        }
    }
}
