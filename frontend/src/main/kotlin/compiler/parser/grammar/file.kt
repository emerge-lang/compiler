package compiler.parser.grammar

import compiler.ast.ASTPackageDeclaration
import compiler.ast.AstImportDeclaration
import compiler.ast.AstPackageName
import compiler.ast.AstTypeAlias
import compiler.ast.AstVisibility
import compiler.ast.VariableDeclaration
import compiler.ast.type.TypeReference
import compiler.lexer.IdentifierToken
import compiler.lexer.Keyword
import compiler.lexer.KeywordToken
import compiler.lexer.Operator
import compiler.lexer.OperatorToken
import compiler.parser.isSemanticNewline
import compiler.parser.grammar.dsl.astTransformation
import compiler.parser.grammar.dsl.eitherOf
import compiler.parser.grammar.dsl.flatten
import compiler.parser.grammar.dsl.sequence
import compiler.parser.grammar.rule.Rule
import compiler.transact.Position
import compiler.transact.TransactionalSequence

val ModuleOrPackageName = sequence("module or package name") {
    ref(Identifier)

    repeating {
        operator(Operator.DOT)
        ref(Identifier)
    }
}
    .astTransformation { tokens ->
        val identifiers = ArrayList<IdentifierToken>()

        while (tokens.hasNext()) {
            // collect the identifier
            identifiers.add(tokens.next()!! as IdentifierToken)

            // skip the dot, if there
            tokens.next()
        }

        AstPackageName(identifiers)
    }

val PackageDeclaration = sequence("package declaration") {
    keyword(Keyword.PACKAGE)

    ref(ModuleOrPackageName)

    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        @Suppress("UNCHECKED_CAST") // ModuleOrPackageName is a Rule<Array<String>>
        val packageName = tokens.next()!! as AstPackageName

        ASTPackageDeclaration(keyword, packageName)
    }

val WildcardImportDeclaration: Rule<AstImportDeclaration> = sequence("wildcard import") {
    keyword(Keyword.IMPORT)

    repeatingAtLeastOnce {
        ref(Identifier)
        operator(Operator.DOT)
    }

    operator(Operator.TIMES)
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        val remainingTokens = tokens.takeWhile { it !is OperatorToken || !isSemanticNewline(it) }
        val packageIdentifiers = remainingTokens.filterIsInstance<IdentifierToken>()
        val wildcardToken = remainingTokens.last() as OperatorToken
        AstImportDeclaration(keyword.span..wildcardToken.span, packageIdentifiers, listOf(
            IdentifierToken(wildcardToken.operator.text, wildcardToken.span)
        ))
    }

val SingleElementImportDeclaration: Rule<AstImportDeclaration> = sequence("single element import") {
    keyword(Keyword.IMPORT)

    repeatingAtLeastOnce {
        ref(Identifier)
        operator(Operator.DOT)
    }

    ref(Identifier)
    optional {
        keyword(Keyword.AS)
        ref(Identifier)
    }
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        val keyword = tokens.next()!! as KeywordToken
        val identifiers = tokens.takeWhile { token ->
            (token !is KeywordToken || token.keyword != Keyword.AS) &&
                (token !is OperatorToken || !isSemanticNewline(token))
        }.filterIsInstance<IdentifierToken>()
        val alias = (tokens.peek() as? KeywordToken)?.takeIf { it.keyword == Keyword.AS }?.let {
            tokens.next()
            tokens.next() as IdentifierToken
        }
        AstImportDeclaration(
            keyword.span..(alias?.span ?: identifiers.last().span),
            identifiers.subList(0, identifiers.size - 1),
            identifiers.subList(identifiers.size - 1, identifiers.size),
            alias,
        )
    }

val MultipleElementImportDeclaration: Rule<AstImportDeclaration> = sequence("multiple element import") {
    keyword(Keyword.IMPORT)

    repeatingAtLeastOnce {
        ref(Identifier)
        operator(Operator.DOT)
    }

    operator(Operator.CBRACE_OPEN)
    optional {
        ref(Identifier)
        repeating {
            operator(Operator.COMMA)
            ref(Identifier)
        }
    }
    operator(Operator.CBRACE_CLOSE)
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        val keyword = tokens.next() as KeywordToken
        val packageTokens = tokens
            .takeWhile { it !is OperatorToken || it.operator != Operator.CBRACE_OPEN }
            .filterIsInstance<IdentifierToken>()

        val symbolTokens = tokens
            .remainingToList()
            .filterIsInstance<IdentifierToken>()

        AstImportDeclaration(
            keyword.span .. symbolTokens.last().span,
            packageTokens,
            symbolTokens,
        )
    }

val ImportDeclaration: Rule<AstImportDeclaration> = eitherOf("import declaration") {
    ref(SingleElementImportDeclaration)
    ref(MultipleElementImportDeclaration)
    ref(WildcardImportDeclaration)
}
    .astTransformation { tokens -> tokens.next() as AstImportDeclaration }

val TopLevelVariableDeclaration = sequence("toplevel variable declaration") {
    ref(VariableDeclaration)
    ref(SemanticNewline)
}
    .astTransformation { tokens -> tokens.next()!! as VariableDeclaration }

val TypeAliasDeclaration = sequence("typealias declaration") {
    optional {
        ref(Visibility)
    }
    keyword(Keyword.TYPEALIAS)
    ref(Identifier)
    operator(Operator.ASSIGNMENT)
    ref(Type)
    ref(SemanticNewline)
}
    .astTransformation { tokens ->
        var next = tokens.next()!!
        val visibility = next as? AstVisibility
        if (visibility != null) {
            next = tokens.next()!!
        }
        val keyword = next as KeywordToken
        val name = tokens.next() as IdentifierToken
        tokens.next() // =
        val aliasedType = tokens.next() as TypeReference
        AstTypeAlias(visibility, keyword, name, aliasedType)
    }

val SourceFileGrammar: Rule<TransactionalSequence<Any, Position>> = sequence("source file") {
    repeatingAtLeastOnce {
        eitherOf {
            ref(PackageDeclaration)
            ref(ImportDeclaration)
            ref(TopLevelVariableDeclaration)
            ref(StandaloneFunctionDeclaration)
            ref(BaseTypeDefinition)
            ref(TypeAliasDeclaration)
        }
    }
    endOfInput()
}
    .flatten()