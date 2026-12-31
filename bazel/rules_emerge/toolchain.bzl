EmergeToolsInfo = provider(
    doc = "location of the emerge toolchain and how to invoke it",
    fields = {
        "version": "the version of the emerge toolchain; the official release version",
        "base_command": "list of strings; the base command to invoke the toolchain",
    },
)

def _emerge_toolchain_on_linux_impl(ctx):
    directory = "/opt/emerge-toolchain/" + ctx.attr.version
    toolchain_info = platform_common.ToolchainInfo(
        emerge_toolchain_info = EmergeToolsInfo(
            version = ctx.attr.version,
            base_command = [
                directory + "/jre/bin/java",
                "--enable-native-access=ALL-UNNAMED",
                "-jar",
                directory + "/bin/toolchain.jar",
                "--toolchain-config",
                directory + "/toolchain-config.yml",
            ],
        ),
    )
    return [toolchain_info]

emerge_toolchain_on_linux = rule(
    implementation = _emerge_toolchain_on_linux_impl,
    attrs = {
        "version": attr.string(mandatory = True),
    },
)

def _emerge_toolchain_on_windows_impl(ctx):
    toolchain_dir = None
    for f in ctx.files.toolchain_files:
        fdir = f.dirname
        if toolchain_dir == None:
            toolchain_dir = fdir
            continue

        if len(toolchain_dir) > len(fdir):
            toolchain_dir = fdir

    toolchain_info = platform_common.ToolchainInfo(
        emerge_toolchain_info = EmergeToolsInfo(
            version = ctx.attr.version,
            base_command = [
                toolchain_dir + "\\jre\\bin\\java",
                "--enable-native-access=ALL-UNNAMED",
                "-jar",
                toolchain_dir + "\\bin\\toolchain.jar",
                "--toolchain-config",
                toolchain_dir + "\\toolchain-config.yml",
            ],
        ),
    )
    return [toolchain_info]

emerge_toolchain_on_windows = rule(
    implementation = _emerge_toolchain_on_windows_impl,
    attrs = {
        "version": attr.string(mandatory = True),
        "toolchain_files": attr.label(
            cfg = "exec",
            mandatory = True,
            doc = "the all_files filegroup of the toolchain archive built for this host architecture",
        ),
    },
)

# the host architectures the compiler is distributed for, as (constraint value, name suffix). The compiler itself
# compiles for all of _TARGET_OPERATING_SYSTEMS, whichever of these it runs on. The target architecture is not decided
# here but by //target:selected_target
_HOST_ARCHITECTURES = [
    ("@platforms//cpu:x86_64", "x86_64"),
    ("@platforms//cpu:arm64", "aarch64"),
]

_TARGET_OPERATING_SYSTEMS = ["linux", "android"]

def _register_toolchain_for_host(host_os, cpu_constraint, architecture, toolchain):
    # a toolchain cannot be compatible with either of two operating systems, so there is one per target OS
    for target_os in _TARGET_OPERATING_SYSTEMS:
        native.toolchain(
            name = "emerge_" + host_os + "_" + architecture + "_to_" + target_os + "_toolchain",
            exec_compatible_with = [
                "@platforms//os:" + host_os,
                cpu_constraint,
            ],
            target_compatible_with = [
                "@platforms//os:" + target_os,
            ],
            toolchain = toolchain,
            toolchain_type = "@rules_emerge//:toolchain",
        )

def register_emerge_toolchains(version):
    # one toolchain per host OS/CPU and target OS; their constraints are mutually exclusive, so the order in which
    # register_toolchains picks them up does not matter

    # on linux the toolchain is installed, not downloaded, and always to the same place, so one rule instance
    # serves both architectures; see roadmap item 30 for making this hermetic
    emerge_toolchain_on_linux(
        name = "emerge_toolchain_on_linux",
        version = version,
    )
    for (cpu_constraint, architecture) in _HOST_ARCHITECTURES:
        _register_toolchain_for_host("linux", cpu_constraint, architecture, "@rules_emerge//:emerge_toolchain_on_linux")

    for (cpu_constraint, architecture) in _HOST_ARCHITECTURES:
        emerge_toolchain_on_windows(
            name = "emerge_toolchain_on_windows_" + architecture,
            version = version,
            toolchain_files = "@toolchain-windows-" + architecture + "//:all_files",
        )
        _register_toolchain_for_host("windows", cpu_constraint, architecture, "@rules_emerge//:emerge_toolchain_on_windows_" + architecture)
