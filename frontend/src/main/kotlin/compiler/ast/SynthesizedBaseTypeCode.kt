package compiler.ast

import compiler.ast.type.AstSimpleTypeReference
import io.github.tmarsteel.emerge.common.CanonicalElementName

/**
 * Code the compiler adds to a base type declaration, e.g. the `take` function of a `unique class`
 * ([UniqueClassCode]).
 *
 * It is written as AST, so that it is bound and analysed exactly like code written by hand: overriding, `nothrow`,
 * visibility and so on are checked as for any other code. Whether a [Provider] applies is decided from the syntax
 * of the declaration alone, as binding must not do semantic analysis; checks that need more than that belong in the
 * semantic analysis phases of the type.
 */
interface SynthesizedBaseTypeCode {
    /** supertypes added to the declared ones */
    val supertypes: List<AstSimpleTypeReference> get() = emptyList()

    /** member functions added to the type */
    val memberFunctions: List<BaseTypeMemberFunctionDeclaration> get() = emptyList()

    /** global variables added to the source file the type is declared in */
    val fileLevelVariables: List<VariableDeclaration> get() = emptyList()

    fun interface Provider {
        /**
         * @param canonicalName the canonical name of the type declared by [declaration]
         * @return the code to add to [declaration]; `null` if this provider doesn't apply to it
         */
        fun synthesizeFor(declaration: BaseTypeDeclaration, canonicalName: CanonicalElementName.BaseType): SynthesizedBaseTypeCode?
    }

    companion object {
        // lazy, because the providers implement this interface: if one of them is loaded first, the JVM initializes
        // this interface in the middle of initializing the provider, which then is still null here
        val PROVIDERS: List<Provider> by lazy {
            listOf(
                UniqueClassCode,
                AtomCode,
            )
        }
    }
}
