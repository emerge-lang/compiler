package io.github.tmarsteel.emerge.common.config

import com.fasterxml.jackson.annotation.JsonProperty
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import java.nio.file.Path

data class ConfigModuleDefinition(
    @param:JsonProperty("name")
    val name: CanonicalElementName.Package,

    @param:JsonProperty("sources")
    @param:JsonDeserialize(using = DirectoryDeserializer::class)
    val sourceDirectory: Path,

    @param:JsonProperty("uses")
    val uses: Set<CanonicalElementName.Package> = emptySet()
) {
    companion object {
        /** @return what the module with the given name uses without declaring it */
        fun getImplicitlyUsedModules(name: CanonicalElementName.Package): Set<CanonicalElementName.Package> = when (name) {
            EmergeConstants.CoreModule.NAME -> emptySet()
            EmergeConstants.StdModule.NAME -> setOf(EmergeConstants.CoreModule.NAME)
            else -> setOf(EmergeConstants.CoreModule.NAME, EmergeConstants.StdModule.NAME)
        }
    }
}
