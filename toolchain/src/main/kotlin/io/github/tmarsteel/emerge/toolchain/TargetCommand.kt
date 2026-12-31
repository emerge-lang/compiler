package io.github.tmarsteel.emerge.toolchain

import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.PrintMessage
import com.github.ajalt.clikt.core.requireObject
import com.github.ajalt.clikt.parameters.options.defaultLazy
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.types.choice
import io.github.tmarsteel.emerge.backend.api.EmergeBackend
import io.github.tmarsteel.emerge.toolchain.config.ToolchainConfig

/**
 * Base for the commands that build a program, or parts of it, for one target.
 *
 * An instance is good for one run only.
 */
abstract class TargetCommand(name: String, help: String) : CliktCommand(name = name, help = help) {
    protected val toolchainConfig by requireObject<ToolchainConfig>()

    protected val targetName by option("--target", help = "The target to compile for, as named in the toolchain configuration. Defaults to the target matching this host's OS and architecture")
        .choice(*targetBackends.keys.sorted().toTypedArray())
        .defaultLazy(defaultForHelp = "") { findHostTargetName() }

    private val backend: EmergeBackend<*> by lazy { targetBackends.getValue(targetName) }
    protected val compiler: TargetCompiler by lazy { TargetCompiler(toolchainConfig, backend, echo = { echo(it) }) }

    private fun findHostTargetName(): String = targetBackends.entries.firstOrNull { it.value.isNative }?.key
        ?: throw CliktError("There is no target matching this host's OS and architecture. Choose one with --target: ${toolchainConfig.targetConfigs.keys.sorted().joinToString()}")

    final override fun run() {
        try {
            runForTarget()
        } catch (ex: CompilationAbortedException) {
            throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
        }
    }

    protected abstract fun runForTarget()
}
