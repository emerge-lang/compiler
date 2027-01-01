package io.github.tmarsteel.emerge.toolchain.config

import com.fasterxml.jackson.annotation.JsonSetter
import com.fasterxml.jackson.annotation.Nulls
import com.fasterxml.jackson.databind.annotation.JsonDeserialize
import io.github.tmarsteel.emerge.common.CanonicalElementName
import io.github.tmarsteel.emerge.common.config.ConfigModuleDefinition
import io.github.tmarsteel.emerge.common.config.DirectoryDeserializer
import java.nio.file.Path

/**
 * Describes a project for [io.github.tmarsteel.emerge.toolchain.CompileProjectCommand]. Doesn't mention any target, a project
 * can be compiled for all of them.
 */
data class ProjectConfig(
    /** has a subdirectory for each target and profile */
    val buildDirectory: Path,
    val modules: Map<CanonicalElementName.Package, Module>,
    @param:JsonSetter(contentNulls = Nulls.FAIL)
    val executables: Map<String, Executable> = emptyMap(),
    val profiles: Map<String, ProfileDefinition> = emptyMap(),
) {
    data class Module(
        @param:JsonDeserialize(using = DirectoryDeserializer::class)
        val sources: Path,

        val uses: Set<CanonicalElementName.Package> = emptySet(),

        /**
         * If true, the module is compiled every time. If false, only if there is no result of an earlier build. That is
         * for libraries, whose sources aren't expected to change.
         */
        val assumeChanged: Boolean = true,
    )

    data class Executable(
        /** the one with the main function */
        val module: CanonicalElementName.Package,
        val positionIndependentExecutable: Boolean = true,
    )

    /** The options that are null are taken from the profile it [extends] */
    data class ProfileDefinition(
        val extends: String? = null,
        val emitDebugInfo: Boolean? = null,
        val wholeProgram: Boolean? = null,
    )

    data class Profile(
        val emitDebugInfo: Boolean,
        /** compile each executable at once with all its modules, instead of module by module */
        val wholeProgram: Boolean,
    )

    val moduleDefinitions: List<ConfigModuleDefinition> get() = modules.map { (name, module) ->
        ConfigModuleDefinition(name, module.sources, module.uses)
    }

    /**
     * @throws InvalidProjectException if there is no such profile, or it is not defined properly
     */
    fun getProfile(name: String): Profile = getProfile(name, emptyList())

    private fun getProfile(name: String, extendedBy: List<String>): Profile {
        if (name in extendedBy) {
            throw InvalidProjectException("The profile $name extends itself: ${(extendedBy + name).joinToString(" -> ")}")
        }

        val definition = profiles[name]
        val base = when {
            definition?.extends != null -> getProfile(definition.extends, extendedBy + name)
            name in PREDEFINED_PROFILES -> PREDEFINED_PROFILES.getValue(name)
            definition != null -> getProfile(DEFAULT_PROFILE, extendedBy + name)
            else -> throw InvalidProjectException("There is no profile $name; available: ${(PREDEFINED_PROFILES.keys + profiles.keys).joinToString()}")
        }
        return Profile(definition?.emitDebugInfo ?: base.emitDebugInfo, definition?.wholeProgram ?: base.wholeProgram)
    }

    companion object {
        const val DEFAULT_PROFILE = "debug"
        private val PREDEFINED_PROFILES = mapOf(
            DEFAULT_PROFILE to Profile(emitDebugInfo = true, wholeProgram = false),
            // TODO: wholeProgram = true once the compiler optimizes; until then it only takes longer
            "release" to Profile(emitDebugInfo = false, wholeProgram = false),
        )
    }
}

class InvalidProjectException(message: String) : RuntimeException(message)
