load("//:emerge_module.bzl", "BuiltinModulesInfo", "ModuleInfo")
load("//target:triple.bzl", "LlvmTargetTriple")
load("@android_ndk_location//:location.bzl", "ANDROID_NDK_HOME")

def _emit_debug_info_transition_impl(settings, attr):
    return {"//:emit_debug_info": attr.emit_debug_info}

# the modules are compiled on their own, so this is how they get to know about the attribute of the binary
_emit_debug_info_transition = transition(
    implementation = _emit_debug_info_transition_impl,
    inputs = [],
    outputs = ["//:emit_debug_info"],
)

def _emerge_binary_impl(ctx):
    llvm_target_triple = ctx.attr._triple[LlvmTargetTriple].triple

    # only for the target that needs it, so that the others don't get rebuilt when the NDK changes
    env = {}
    if llvm_target_triple == "aarch64-linux-android":
        if not ANDROID_NDK_HOME:
            fail("Compiling for android needs the android NDK. Set the environment variable ANDROID_NDK_HOME to where it is installed.")
        env["ANDROID_NDK_HOME"] = ANDROID_NDK_HOME

    # a list because of the transition
    root_module = ctx.attr.root_module[0][ModuleInfo]
    builtins = ctx.attr.root_module[0][BuiltinModulesInfo]
    interface_files = depset([builtins.interface_file], transitive = [root_module.interface_files])
    object_files = depset([builtins.object_file], transitive = [root_module.object_files])

    executable = ctx.actions.declare_file(llvm_target_triple + "/" + ctx.attr.executable_name)
    arguments = ctx.actions.args()
    arguments.add_all(interface_files, before_each = "--module")

    toolchain = ctx.toolchains["//:toolchain"].emerge_toolchain_info
    ctx.actions.run(
        executable = toolchain.base_command[0],
        arguments = toolchain.base_command[1:] + [
            "link",
            "--target",
            llvm_target_triple,
            "--output-directory",
            executable.dirname,
            "--executable-name",
            executable.basename,
            # several modules can have a main function; the one of the root module starts the program
            "--entrypoint-module",
            root_module.name,
            "--target-option",
            "position-independent-executable=" + str(ctx.attr.position_independent_executable).lower(),
            arguments,
        ],
        inputs = depset(transitive = [interface_files, object_files]),
        outputs = [executable],
        mnemonic = "EmergeLink",
        progress_message = "Linking emerge binary %{output}",
        toolchain = Label("//:toolchain"),
        # this is necessary so that io.github.tmarsteel.emerge.backend.llvm.ToolDiscoverer can find dependencies
        # on the system. On linux this is use to find LLVM tools, and on windows even powershell
        use_default_shell_env = True,
        env = env,
    )
    return DefaultInfo(files = depset([executable]))

emerge_binary = rule(
    toolchains = ["//:toolchain"],
    implementation = _emerge_binary_impl,
    attrs = {
        "root_module": attr.label(
            mandatory = True,
            allow_files = False,
            # this rules out the modules that come with the toolchain
            providers = [ModuleInfo, BuiltinModulesInfo],
            cfg = _emit_debug_info_transition,
        ),
        "executable_name": attr.string(default = "runnable", doc = "The name of the executable file. Has to be different for each emerge_binary in the same package."),
        "emit_debug_info": attr.bool(default = True, doc = "If true, the executable will contain debugging symbols (variable names and types). Line numbers and function names are always included."),
        "position_independent_executable": attr.bool(default = True, doc = "If true, the executable can be loaded at any address, so that address space layout randomization applies to it. If false, it is always loaded at the same address."),
        "_triple": attr.label(
            default = "//target:selected_target_triple",
        ),
    },
)
