package io.github.tmarsteel.emerge.backend.llvm

import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.ir.IrModule
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants

/**
 * Tells what of a program is defined in the object file that is being generated. Everything else is defined in
 * another one, so it only gets declared.
 */
class ModuleOwnership private constructor(
    val ownedModules: List<IrModule>,
    private val foreignPackages: Set<CanonicalElementName.Package>,
) {
    fun isOwned(element: CanonicalElementName): Boolean = when (element) {
        is CanonicalElementName.Package -> element !in foreignPackages
        is CanonicalElementName.BaseType -> isOwned(element.packageName)
        is CanonicalElementName.Function -> isOwned(element.parent)
        is CanonicalElementName.Global -> isOwned(element.parent)
    }

    /**
     * Whether the object file holds what there must be exactly one of in the program, but that isn't declared in any
     * emerge source: the entrypoint, the typeinfo for arrays, ...
     */
    val ownsRuntime: Boolean = isOwned(EmergeConstants.CoreModule.NAME)

    companion object {
        /** there is only one object file */
        val EVERYTHING = ModuleOwnership(emptyList(), emptySet())

        fun of(softwareContext: IrSoftwareContext, unit: CompilationUnit): ModuleOwnership {
            val (ownedModules, foreignModules) = softwareContext.modules.partition { it.name in unit.modules }
            return ModuleOwnership(ownedModules, foreignModules.flatMap { it.packages }.map { it.name }.toSet())
        }
    }
}
