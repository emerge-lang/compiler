package compiler.ast

import compiler.binding.BoundImportDeclaration
import compiler.binding.context.CTContext
import compiler.lexer.IdentifierToken
import compiler.lexer.Operator
import compiler.lexer.Span

/**
 * An import statement
 */
class AstImportDeclaration(
    override val declaredAt: Span,
    /**
     * The identifiers of the package in order of the source: `import pkg1.pkg2.component` => `[pkg1, pkg2]`
     */
    val packageIdentifiers: List<IdentifierToken>,

    /**
     * The symbols/simple-names that are being imported.
     * * `import pkg1.pkg2.component` => `[component]`
     * * `import pkg1.pkg2.*` => `[*]`
     * * `import pkg1.pkg2.{A, B}` => `[A, B]`
     */
    val symbols: List<IdentifierToken>,

    /** The local name assigned to a single-symbol import, if present. */
    val alias: IdentifierToken? = null,
) : AstFileLevelDeclaration {
    init {
        require(alias == null || (symbols.size == 1 && symbols.single().value != Operator.TIMES.text)) {
            "Only single-symbol imports may have an alias"
        }
    }

    fun localNameToken(symbol: IdentifierToken): IdentifierToken = alias ?: symbol

    fun localName(symbol: IdentifierToken): String = localNameToken(symbol).value

    fun bindTo(context: CTContext): BoundImportDeclaration {
        return BoundImportDeclaration(context, this)
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other?.javaClass != javaClass) return false

        other as AstImportDeclaration

        if (packageIdentifiers != other.packageIdentifiers) return false
        if (symbols != other.symbols) return false
        if (alias != other.alias) return false

        return true
    }

    override fun hashCode(): Int {
        var result = packageIdentifiers.hashCode()
        result *= 31 + symbols.hashCode()
        if (alias != null) {
            result = 31 * result + alias.hashCode()
        }
        return result
    }

    override fun toString(): String {
        val import = packageIdentifiers.joinToString(transform = { it.value }, separator = ".", postfix = ".{") +
            symbols.joinToString(transform = { it.value }, separator = ", ", postfix = "}")
        return if (alias == null) import else "$import as ${alias.value}"
    }
}
