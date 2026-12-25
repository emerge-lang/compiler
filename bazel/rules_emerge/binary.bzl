load("//:emerge_module.bzl", "ModuleInfo", "emerge_module_internal")
load("//target:triple.bzl", "LlvmTargetTriple")
load("@android_ndk_location//:location.bzl", "ANDROID_NDK_HOME")

def _build_project_config_json(
        path_from_project_config_toolchain_cwd,
        target_triple,
        output_directory,
        all_modules,
        emit_debug_info,
        position_independent_executable):
    return {
        "modules": [{
            "name": module.name,
            "sources": path_from_project_config_toolchain_cwd + module.source_directory.path,
            "uses": [dep.name for dep in module.uses.to_list()],
        } for module in all_modules if module.source_directory != None],
        "targets": {
            target_triple: {
                "output-directory": path_from_project_config_toolchain_cwd + output_directory,
                "emit-debug-info": emit_debug_info,
                "position-independent-executable": position_independent_executable,
            },
        },
    }

def _emerge_binary_impl(ctx):
    llvm_target_triple = ctx.attr._triple[LlvmTargetTriple].triple

    # only for the target that needs it, so that the others don't get rebuilt when the NDK changes
    env = {}
    if llvm_target_triple == "aarch64-linux-android":
        if not ANDROID_NDK_HOME:
            fail("Compiling for android needs the android NDK. Set the environment variable ANDROID_NDK_HOME to where it is installed.")
        env["ANDROID_NDK_HOME"] = ANDROID_NDK_HOME

    root_module = ctx.attr.root_module[ModuleInfo]
    all_modules = depset([root_module], transitive = [root_module.uses]).to_list()
    project_config_file = ctx.actions.declare_file("project-config.json")
    path_from_project_config_toolchain_cwd = "../" * (project_config_file.root.path.count("/") + 1)
    output_file = ctx.actions.declare_file(llvm_target_triple + "/runnable")
    ctx.actions.write(
        output = project_config_file,
        content = json.encode(_build_project_config_json(
            path_from_project_config_toolchain_cwd,
            llvm_target_triple,
            output_file.dirname,
            all_modules,
            ctx.attr.emit_debug_info,
            ctx.attr.position_independent_executable,
        )),
    )

    all_src_files = depset(transitive = [depset([f for f in m.source_files]) for m in all_modules])
    toolchain = ctx.toolchains["//:toolchain"].emerge_toolchain_info

    ctx.actions.run(
        executable = toolchain.base_command[0],
        arguments = toolchain.base_command[1:] + [
            "project",
            "--project-config",
            project_config_file.path,
            "compile",
            "--target",
            llvm_target_triple,
        ],
        inputs = all_src_files.to_list() + [project_config_file],
        outputs = [output_file],
        progress_message = "Compiling binary {}; {} emerge modules: {}".format(output_file.path, len(all_modules), [m.name for m in all_modules]),
        toolchain = Label("//:toolchain"),
        # this is necessary so that io.github.tmarsteel.emerge.backend.llvm.ToolDiscoverer can find dependencies
        # on the system. On linux this is use to find LLVM tools, and on windows even powershell
        use_default_shell_env = True,
        env = env,
    )
    return DefaultInfo(files = depset([output_file]))

emerge_binary = rule(
    toolchains = ["//:toolchain"],
    implementation = _emerge_binary_impl,
    attrs = {
        "root_module": attr.label(mandatory = True, allow_files = False, allow_rules = ["emerge_module_internal"]),
        "emit_debug_info": attr.bool(default = True, doc = "If true, the executable will contain debugging symbols (variable names and types). Line numbers and function names are always included."),
        "position_independent_executable": attr.bool(default = True, doc = "If true, the executable can be loaded at any address, so that address space layout randomization applies to it. If false, it is always loaded at the same address."),
        "_triple": attr.label(
            default = "//target:selected_target_triple",
        ),
    },
)
