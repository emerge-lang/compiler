package compiler.ast

import compiler.ast.type.TypeReference
import compiler.binding.BoundTypeAlias
import compiler.binding.BoundVisibility
import compiler.binding.context.CTContext
import compiler.lexer.IdentifierToken
import compiler.lexer.KeywordToken

class AstTypeAlias(
    val visibility: AstVisibility?,
    val typealiasKeyword: KeywordToken,
    val name: IdentifierToken,
    val aliasedType: TypeReference,
) : AstFileLevelDeclaration {
    override val declaredAt = name.span

    fun bindTo(fileContext: CTContext): BoundTypeAlias {
        return BoundTypeAlias(
            fileContext,
            this,
            visibility?.bindTo(fileContext) ?: BoundVisibility.default(fileContext),
        )
    }
}
