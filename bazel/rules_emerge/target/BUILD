load("@bazel_skylib//lib:selects.bzl", "selects")
load("//target:target.bzl", "selected_target")
load("//target:triple.bzl", "selected_target_triple")

exports_files(["target.bzl", "triple.bzl"])

config_setting(
    name = "is_amd64",
    constraint_values = [
        "@platforms//cpu:x86_64",
    ],
)

config_setting(
    name = "is_arm64",
    constraint_values = [
        "@platforms//cpu:arm64",
    ],
)

config_setting(
    name = "is_linux",
    constraint_values = [
        "@platforms//os:linux",
    ],
)

config_setting(
    name = "is_android",
    constraint_values = [
        "@platforms//os:android",
    ],
)

selects.config_setting_group(
    name = "linux_amd64",
    match_all = [
        ":is_linux",
        ":is_amd64",
    ],
)

selects.config_setting_group(
    name = "linux_arm64",
    match_all = [
        ":is_linux",
        ":is_arm64",
    ],
)

selects.config_setting_group(
    name = "android_arm64",
    match_all = [
        ":is_android",
        ":is_arm64",
    ],
)

_EMERGE_TARGET_NAME = select(
    {
        ":linux_amd64": "x86_64-pc-linux-gnu",
        ":linux_arm64": "aarch64-unknown-linux-gnu",
        ":android_arm64": "aarch64-linux-android",
    },
    no_match_error = "The emerge compiler builds for linux on x86_64 and on arm64, and for android on arm64. Pick a Bazel platform " +
                     "for one of them with --platforms, e.g. --platforms=//:linux_x64; by default Bazel builds for the OS and CPU " +
                     "of the host, which is why this has to be said explicitly.",
)

selected_target(
    name = "selected_target",
    target_name = _EMERGE_TARGET_NAME,
    visibility = ["//visibility:public"],
)

# Deprecated compatibility label; new rules should depend on :selected_target.
selected_target_triple(
    name = "selected_target_triple",
    triple = _EMERGE_TARGET_NAME,
    visibility = ["//visibility:public"],
)
