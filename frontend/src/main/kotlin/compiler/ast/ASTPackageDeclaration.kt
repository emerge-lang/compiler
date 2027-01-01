package compiler.ast

import compiler.lexer.KeywordToken

/**
 * The package declaration on top of a file.
 */
class ASTPackageDeclaration(
    val packageKeyword: KeywordToken,
    val packageName: AstPackageName,
) : AstFileLevelDeclaration {
    override val declaredAt = packageKeyword.span
}