package io.github.tmarsteel.emerge.backend.noop

import io.github.tmarsteel.emerge.backend.api.TargetOptions
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.backend.api.CompilationUnit
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.backend.api.ir.IrSoftwareContext
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.EmergeConstants
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import java.nio.file.Path

class NoopBackend : EmergeBackend<NoopBackend.Config> {
    override val targetName = "noop"
    override val isNative = false

    override val toolchainConfigKClass = Config::class

    override fun getTargetSpecificModules(
        toolchainConfig: Config,
    ): Iterable<ConfigModuleDefinition> {
        return listOf(ConfigModuleDefinition(
            EmergeConstants.PlatformModule.NAME,
            toolchainConfig.platformSources,
        ))
    }

    override fun compile(toolchainConfig: Config, options: TargetOptions, softwareContext: IrSoftwareContext, unit: CompilationUnit, objectFile: Path) {

    }

    override fun link(
        toolchainConfig: Config,
        options: TargetOptions,
        objectFiles: List<Path>,
        modulesInInitializationOrder: List<CanonicalElementName.Package>,
        entrypointModule: CanonicalElementName.Package,
        executableFile: Path,
    ) {

    }

    data class Config(
        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val platformSources: Path
    )
}