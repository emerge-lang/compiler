load("@bazel_skylib//rules:common_settings.bzl", "bool_flag")
load(":toolchain.bzl", "register_emerge_toolchains")

exports_files(srcs = [
    "android_ndk.bzl",
    "binary.bzl",
    "emerge_module.bzl",
    "toolchain.bzl",
])

toolchain_type(name = "toolchain")

# not to be set by users: emerge_binary sets this according to its attribute of the same name
bool_flag(
    name = "emit_debug_info",
    build_setting_default = True,
    visibility = ["//visibility:public"],
)

register_emerge_toolchains(module_version())
