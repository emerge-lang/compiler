package compiler.diagnostic

import compiler.ast.BaseTypeMemberVariableDeclaration
import compiler.binding.type.BoundTypeReference

/**
 * A `const` object must never be observed in different states, so everything reachable from the members of a const
 * class has to be `const`, too.
 */
class ConstClassMemberNotConstDiagnostic(
    val memberVariable: BaseTypeMemberVariableDeclaration,
    className: String,
    type: BoundTypeReference,
) : Diagnostic(
    Severity.ERROR,
    "Member variable ${memberVariable.name.value} of the const class $className has the type $type, which is not const throughout. All members of a const class must be const.",
    memberVariable.variableDeclaration.type?.span ?: memberVariable.span,
)
