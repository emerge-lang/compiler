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

    protected val target by option("--target", help = "The platform to compile for, as in the toolchain configuration. Defaults to the one this is running on")
        .choice(backends)
        .defaultLazy(defaultForHelp = "") { getNativeTarget() }

    protected val compiler: TargetCompiler by lazy { TargetCompiler(toolchainConfig, target, echo = { echo(it) }) }

    private fun getNativeTarget(): EmergeBackend<*> = backends.values.firstOrNull { it.isNative }
        ?: throw CliktError("There is no target for the platform that this is running on. Choose one with --target: ${toolchainConfig.backendConfigs.keys.map { it.targetName }.sorted().joinToString()}")

    final override fun run() {
        try {
            runForTarget()
        } catch (ex: CompilationAbortedException) {
            throw PrintMessage(ex.message!!, statusCode = 1, printError = true)
        }
    }

    protected abstract fun runForTarget()
}
