package compiler.compiler.parser

import compiler.ast.AstImportDeclaration
import compiler.compiler.negative.lexCode
import compiler.lexer.IdentifierToken
import compiler.lexer.Span
import compiler.parser.grammar.ImportDeclaration
import compiler.parser.grammar.dsl.astTransformation
import compiler.parser.grammar.dsl.sequence
import compiler.parser.grammar.rule.MatchingResult
import compiler.parser.grammar.rule.Rule
import compiler.parser.grammar.rule.matchAgainst
import io.kotest.assertions.throwables.shouldThrow
import io.kotest.core.spec.style.FreeSpec
import io.kotest.matchers.nulls.shouldNotBeNull
import io.kotest.matchers.shouldBe
import io.kotest.matchers.shouldNotBe
import io.kotest.matchers.types.shouldBeInstanceOf

class ImportDeclarationTest : FreeSpec({
    "a single-element import with an alias" {
        val declaration = parseImport("import emerge.platform.print as platformPrint\n")

        declaration.packageIdentifiers.map { it.value } shouldBe listOf("emerge", "platform")
        declaration.symbols.map { it.value } shouldBe listOf("print")
        val alias = declaration.alias.shouldNotBeNull()
        alias.value shouldBe "platformPrint"
        declaration.localName(declaration.symbols.single()) shouldBe "platformPrint"
        declaration.localNameToken(declaration.symbols.single()).span shouldBe alias.span
        declaration.declaredAt.toColumnNumber shouldBe alias.span.toColumnNumber
        declaration.toString() shouldBe "emerge.platform.{print} as platformPrint"
    }

    "a single-element import without an alias" {
        val declaration = parseImport("import emerge.std.HashMap\n")

        declaration.packageIdentifiers.map { it.value } shouldBe listOf("emerge", "std")
        declaration.symbols.map { it.value } shouldBe listOf("HashMap")
        declaration.alias shouldBe null
        declaration.localName(declaration.symbols.single()) shouldBe "HashMap"
        declaration.localNameToken(declaration.symbols.single()).span shouldBe declaration.symbols.single().span
        declaration.declaredAt.toColumnNumber shouldBe declaration.symbols.single().span.toColumnNumber
    }

    "a grouped import is unchanged" {
        val declaration = parseImport("import emerge.std.{HashMap, ArrayList}\n")

        declaration.packageIdentifiers.map { it.value } shouldBe listOf("emerge", "std")
        declaration.symbols.map { it.value } shouldBe listOf("HashMap", "ArrayList")
        declaration.alias shouldBe null
    }

    "a wildcard import is unchanged" {
        val declaration = parseImport("import emerge.std.*\n")

        declaration.packageIdentifiers.map { it.value } shouldBe listOf("emerge", "std")
        declaration.symbols.map { it.value } shouldBe listOf("*")
        declaration.alias shouldBe null
    }

    "alias participates in equality and hashing" {
        val declaration = parseImport("import emerge.platform.print as platformPrint\n")
        val equalDeclaration = parseImport("import emerge.platform.print as platformPrint\n")
        val differentAlias = parseImport("import emerge.platform.print as otherPrint\n")
        val noAlias = parseImport("import emerge.platform.print\n")

        declaration shouldBe equalDeclaration
        declaration.hashCode() shouldBe equalDeclaration.hashCode()
        declaration shouldNotBe differentAlias
        declaration shouldNotBe noAlias
    }

    "an alias must have a name" {
        matchImport("import emerge.platform.print as\n").shouldBeInstanceOf<MatchingResult.Error>()
    }

    "grouped and wildcard imports reject aliases" - {
        "grouped" {
            matchImport("import emerge.std.{HashMap, ArrayList} as DefaultMap\n")
                .shouldBeInstanceOf<MatchingResult.Error>()
        }

        "wildcard" {
            matchImport("import emerge.std.* as Everything\n")
                .shouldBeInstanceOf<MatchingResult.Error>()
        }
    }

    "the AST rejects aliases on grouped and wildcard imports" {
        val packageIdentifiers = listOf(IdentifierToken("emerge"))
        val alias = IdentifierToken("Alias")
        shouldThrow<IllegalArgumentException> {
            AstImportDeclaration(
                Span.UNKNOWN,
                packageIdentifiers,
                listOf(IdentifierToken("First"), IdentifierToken("Second")),
                alias,
            )
        }
        shouldThrow<IllegalArgumentException> {
            AstImportDeclaration(Span.UNKNOWN, packageIdentifiers, listOf(IdentifierToken("*")), alias)
        }
    }

    "delimited identifiers are supported throughout an aliased import" {
        val declaration = parseImport("import `emerge`.`platform`.`print` as `platformPrint`\n")

        declaration.packageIdentifiers.map { it.value } shouldBe listOf("emerge", "platform")
        declaration.symbols.map { it.value } shouldBe listOf("print")
        declaration.alias?.value shouldBe "platformPrint"
    }
})

private val CompleteImportDeclaration: Rule<AstImportDeclaration> = sequence {
    ref(ImportDeclaration)
    endOfInput()
}
    .astTransformation { it.next() as AstImportDeclaration }

private fun matchImport(code: String): MatchingResult<AstImportDeclaration> {
    return matchAgainst(lexCode(code, addPackageDeclaration = false), CompleteImportDeclaration)
}

private fun parseImport(code: String): AstImportDeclaration {
    val result = matchImport(code)
    if (result is MatchingResult.Error) {
        throw AssertionError("Failed to parse import: ${result.diagnostic}")
    }
    return (result as MatchingResult.Success).item
}
