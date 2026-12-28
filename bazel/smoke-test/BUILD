load("@rules_emerge//:binary.bzl", "emerge_binary")
load("@rules_emerge//:emerge_module.bzl", "emerge_module")

emerge_module(
    name = "bazelsmoketest",
    source_directory = "src",
    uses = ["//:bazelsmoketestlib"],
)

emerge_module(
    name = "bazelsmoketestlib",
    source_directory = "lib",
)

emerge_binary(
    name = "hello",
    root_module = "//:bazelsmoketest",
)

platform(
    name = "linux_x64",
    constraint_values = [
        "@platforms//os:linux",
        "@platforms//cpu:x86_64",
    ],
)

platform(
    name = "linux_arm64",
    constraint_values = [
        "@platforms//os:linux",
        "@platforms//cpu:arm64",
    ],
)

platform(
    name = "android_arm64",
    constraint_values = [
        "@platforms//os:android",
        "@platforms//cpu:arm64",
    ],
)
