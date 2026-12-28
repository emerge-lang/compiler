package io.github.tmarsteel.emerge.backend.noop

import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import java.nio.file.Path

class NoopBackend : EmergeBackend<NoopBackend.Config, Unit> {
    override val targetName = "noop"

    override val toolchainConfigKClass = Config::class
    override val projectConfigKClass = Unit::class

    override fun getTargetSpecificModules(
        toolchainConfig: Config,
        projectConfig: Unit
    ): Iterable<ConfigModuleDefinition> {
        return listOf(ConfigModuleDefinition(
            EmergeConstants.PlatformModule.NAME,
            toolchainConfig.platformSources,
        ))
    }

    override fun compile(toolchainConfig: Config, projectConfig: Unit, softwareContext: IrSoftwareContext, unit: CompilationUnit, objectFile: Path) {

    }

    // not that there would be any results
    override fun getOutputDirectory(projectConfig: Unit): Path = Path.of("")

    override fun link(
        toolchainConfig: Config,
        projectConfig: Unit,
        objectFiles: List<Path>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
        executableFile: Path,
    ) {

    }

    data class Config(
        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val platformSources: Path
    )
}