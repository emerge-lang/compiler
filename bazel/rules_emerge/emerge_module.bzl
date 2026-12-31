load("@bazel_skylib//rules:common_settings.bzl", "BuildSettingInfo")
load("//target:target.bzl", "EmergeTarget")

ModuleInfo = provider(
    doc = "describes an emerge module and what compiling it resulted in",
    fields = {
        "name": "name of the emerge module, e.g. com.acme.foo",
        "interface_files": "depset of Files; the .emi files of this module and of all that it depends on, directly or " +
                           "indirectly. Not including the ones that come with the toolchain, see BuiltinModulesInfo",
        "location_files": "depset of Files; the .emi-src files next to the interface_files",
        "object_files": "depset of Files; the .o files next to the interface_files",
    },
)

BuiltinModulesInfo = provider(
    doc = "what compiling the modules resulted in that come with the toolchain; they can only be compiled all together",
    fields = {
        "interface_file": "File; the .emi file",
        "location_file": "File; the .emi-src file",
        "object_file": "File; the .o file",
    },
)

def target_options(ctx):
    """
    Returns: the arguments for the options of the target, for a rule with COMPILE_ATTRS
    """
    return ["--target-option", "emit-debug-info=" + str(ctx.attr._emit_debug_info[BuildSettingInfo].value).lower()]

COMPILE_ATTRS = {
    "_target": attr.label(
        default = "//target:selected_target",
    ),
    # Deprecated compatibility for custom rules that still use LlvmTargetTriple.
    "_triple": attr.label(
        default = "//target:selected_target_triple",
    ),
    "_emit_debug_info": attr.label(
        default = "//:emit_debug_info",
    ),
}

def _run_compile_module(ctx, base_name, arguments, inputs, further_outputs = [], **kwargs):
    """
    Args:
        base_name: of the resulting files, as the toolchain chooses it
    Returns: the .o, .emi and .emi-src file
    """
    target_name = ctx.attr._target[EmergeTarget].name

    # all targets can share one output directory, so it needs to have the target name in it
    directory = "{}/{}/".format(target_name, ctx.label.name)
    object_file = ctx.actions.declare_file(directory + base_name + ".o")
    interface_file = ctx.actions.declare_file(directory + base_name + ".emi")
    location_file = ctx.actions.declare_file(directory + base_name + ".emi-src")

    toolchain = ctx.toolchains["//:toolchain"].emerge_toolchain_info
    ctx.actions.run(
        executable = toolchain.base_command[0],
        arguments = toolchain.base_command[1:] + [
            "compile-module",
            "--target",
            target_name,
            "--output-directory",
            object_file.dirname,
        ] + target_options(ctx) + [arguments],
        inputs = inputs,
        outputs = [object_file, interface_file, location_file] + further_outputs,
        toolchain = Label("//:toolchain"),
        # this is necessary so that io.github.tmarsteel.emerge.backend.llvm.ToolDiscoverer can find dependencies
        # on the system. On linux this is use to find LLVM tools, and on windows even powershell
        use_default_shell_env = True,
        **kwargs
    )
    return object_file, interface_file, location_file

def _emerge_builtin_modules_impl(ctx):
    arguments = ctx.actions.args()
    arguments.add("--builtins")
    object_file, interface_file, location_file = _run_compile_module(
        ctx,
        base_name = "builtins",
        arguments = arguments,
        # the sources are part of the toolchain
        inputs = [],
        mnemonic = "EmergeCompileBuiltins",
        progress_message = "Compiling the emerge standard library for " + ctx.attr._target[EmergeTarget].name,
    )
    return [
        DefaultInfo(files = depset([object_file, interface_file])),
        BuiltinModulesInfo(
            object_file = object_file,
            interface_file = interface_file,
            location_file = location_file,
        ),
    ]

emerge_builtin_modules = rule(
    doc = "Compiles the modules that come with the toolchain: the standard library and the ones specific to the target",
    toolchains = ["//:toolchain"],
    implementation = _emerge_builtin_modules_impl,
    attrs = COMPILE_ATTRS,
)

def _emerge_builtin_module_impl(ctx):
    return ModuleInfo(
        name = ctx.attr.emerge_package_name,
        interface_files = depset(),
        location_files = depset(),
        object_files = depset(),
    )

emerge_builtin_module = rule(
    doc = "One of the modules that come with the toolchain, to be named in `uses`. There is nothing to do for it, because " +
          "all other modules depend on emerge_builtin_modules anyway.",
    implementation = _emerge_builtin_module_impl,
    attrs = {
        "emerge_package_name": attr.string(mandatory = True),
    },
)

def _emerge_module_internal_impl(ctx):
    name = ctx.attr.emerge_package_name
    uses = [module[ModuleInfo] for module in ctx.attr.uses]
    builtins = ctx.attr._builtins[BuiltinModulesInfo]

    # what is needed of the dependencies; not the .o files, so that changes to these alone don't matter
    interface_files = depset([builtins.interface_file], transitive = [module.interface_files for module in uses])
    location_files = depset([builtins.location_file], transitive = [module.location_files for module in uses])

    # the .emi-src files are only read to show the location of a declaration in a diagnostic. If there was nothing to
    # show, bazel doesn't have to compile this module again when they change; and that is with any change to the sources
    unused_inputs_list = ctx.actions.declare_file("{}/{}/{}.unused-inputs".format(
        ctx.attr._target[EmergeTarget].name,
        ctx.label.name,
        name,
    ))

    arguments = ctx.actions.args()
    arguments.add("--module", name)
    arguments.add("--sources", ctx.file.source_directory.path)
    arguments.add_all([module.name for module in uses], before_each = "--uses")
    arguments.add_all(interface_files, before_each = "--dependency")
    arguments.add("--unused-inputs-list", unused_inputs_list)

    object_file, interface_file, location_file = _run_compile_module(
        ctx,
        base_name = name,
        arguments = arguments,
        inputs = depset(ctx.files.srcs, transitive = [interface_files, location_files]),
        further_outputs = [unused_inputs_list],
        unused_inputs_list = unused_inputs_list,
        mnemonic = "EmergeCompileModule",
        progress_message = "Compiling emerge module " + name,
    )

    return [
        DefaultInfo(files = depset([object_file, interface_file])),
        ModuleInfo(
            name = name,
            interface_files = depset([interface_file], transitive = [module.interface_files for module in uses]),
            location_files = depset([location_file], transitive = [module.location_files for module in uses]),
            object_files = depset([object_file], transitive = [module.object_files for module in uses]),
        ),
        builtins,
    ]

emerge_module_internal = rule(
    toolchains = ["//:toolchain"],
    implementation = _emerge_module_internal_impl,
    attrs = COMPILE_ATTRS | {
        "emerge_package_name": attr.string(mandatory = True),
        "srcs": attr.label_list(allow_files = [".em"], mandatory = True),
        "source_directory": attr.label(allow_single_file = True, allow_rules = [], mandatory = True),
        "uses": attr.label_list(allow_files = False, providers = [ModuleInfo], default = []),
        "_builtins": attr.label(default = "//builtin_module:builtins", providers = [BuiltinModulesInfo]),
    },
)

def emerge_module(name, source_directory, uses = [], emerge_package_name = None, **kwargs):
    srcs = []
    if source_directory != "":
        srcs = native.glob([source_directory + "/**/*.em"], allow_empty = False)

    emerge_module_internal(
        name = name,
        source_directory = native.package_relative_label(source_directory),
        srcs = srcs,
        uses = uses,
        emerge_package_name = emerge_package_name or name,
        **kwargs
    )
