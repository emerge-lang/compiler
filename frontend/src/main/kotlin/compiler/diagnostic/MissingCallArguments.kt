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

import compiler.binding.BoundParameter
import compiler.binding.type.BoundTypeReference
import compiler.lexer.IdentifierToken

/** Reported when a resolved invocation omits one or more trailing value arguments. */
class MissingCallArguments(
    functionNameReference: IdentifierToken,
    receiverType: BoundTypeReference?,
    parameterTypes: List<BoundTypeReference?>,
    hasUnresolvableImportForFunctionName: Boolean,
    val missingArguments: List<BoundParameter>,
    determineIsHidden: () -> Boolean = { false },
) : UnresolvableFunctionOverloadDiagnostic(
    functionNameReference = functionNameReference,
    receiverType = receiverType,
    parameterTypes = parameterTypes,
    functionDeclaredAtAll = true,
    inapplicableCandidates = emptyList(),
    hasUnresolvableImportForFunctionName = hasUnresolvableImportForFunctionName,
    determineIsHidden = determineIsHidden,
) {
    init {
        require(missingArguments.isNotEmpty())
    }

    override val message: String by lazy {
        val argumentLabel = if (missingArguments.size == 1) "argument" else "arguments"
        val argumentNames = missingArguments.joinToString(", ") { it.name }
        "Missing $argumentLabel $argumentNames for function ${functionNameReference.value}"
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is MissingCallArguments) return false
        if (!super.equals(other)) return false

        return span == other.span && missingArguments == other.missingArguments
    }

    override fun hashCode(): Int {
        var result = super.hashCode()
        result = 31 * result + span.hashCode()
        result = 31 * result + missingArguments.hashCode()
        return result
    }
}
