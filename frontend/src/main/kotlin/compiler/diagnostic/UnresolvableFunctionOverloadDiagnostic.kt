/*
 * Copyright 2018 Tobias Marstaller
 *
 * This program is free software; you can redistribute it and/or
 * modify it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation; either version 3
 * of the License, or (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with this program; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA 02111-1307, USA.
 */

package compiler.diagnostic

import compiler.binding.type.BoundTypeReference
import compiler.diagnostic.rendering.CellBuilder
import compiler.lexer.IdentifierToken

/**
 * Reported when the target function of the invocation expression [expr] cannot be determined
 */
class UnresolvableFunctionOverloadDiagnostic(
    val functionNameReference: IdentifierToken,
    val receiverType: BoundTypeReference?,
    val parameterTypes: List<BoundTypeReference?>,
    val functionDeclaredAtAll: Boolean,
    val inapplicableCandidates: List<InvocationCandidateNotApplicableDiagnostic>,
    val hasUnresolvableImportForFunctionName: Boolean,
    /** see [isHidden] */
    determineIsHidden: () -> Boolean = { false },
    /** The first omitted value parameter when the called name has exactly one candidate. */
    val missingArgumentName: String? = null,
) : Diagnostic(
    if (hasUnresolvableImportForFunctionName) Severity.CONSECUTIVE else Severity.ERROR,
    "Cannot resolve function ${functionNameReference.value}",
    functionNameReference.span,
) {
    /**
     * Whether the type of the receiver has such a function, but it is not exported from a module that is compiled already.
     *
     * Finding that out reads a file, and that is recorded as an input of the compilation. But many of these diagnostics are
     * created and discarded while trying out what an expression means. So this has to wait until it's really needed.
     */
    val isHidden: Boolean by lazy(determineIsHidden)

    override val message: String by lazy {
        if (missingArgumentName != null) {
            "Missing argument $missingArgumentName for function ${functionNameReference.value}"
        } else if (functionDeclaredAtAll) {
            "Function ${functionNameReference.value} is not declared for types ${parameterTypes.typeTupleToString()}"
        } else if (receiverType == null) {
            "Cannot resolve function or type ${functionNameReference.value}"
        } else if (isHidden) {
            "Function ${functionNameReference.value} of $receiverType is not exported, it cannot be accessed from other modules"
        } else {
            "Cannot resolve function ${functionNameReference.value} on receiver of type $receiverType"
        }
    }

    init {
        check(inapplicableCandidates.isEmpty() || inapplicableCandidates.size > 1) {
            "in this case, we should be having just that single inapplicable diagnostic"
        }
    }

    context(builder: CellBuilder)    
    override fun renderBody() {
        with(builder) {
            super.renderBody()

            if (inapplicableCandidates.isNotEmpty()) {
                text("These functions could be invoked, but are not applicable:")
                sourceHints(inapplicableCandidates.map { it.inapplicabilityHint })
            }
        }
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is UnresolvableFunctionOverloadDiagnostic) return false

        if (functionNameReference != other.functionNameReference) return false

        return true
    }

    override fun hashCode(): Int {
        return functionNameReference.hashCode()
    }
}