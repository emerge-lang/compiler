load("//:emerge_module.bzl", "emerge_builtin_module", "emerge_builtin_modules")

# all of the ones below
emerge_builtin_modules(
    name = "builtins",
    visibility = ["//visibility:public"],
)

emerge_builtin_module(
    name = "emerge.core",
    emerge_package_name = "emerge.core",
    visibility = ["//visibility:public"],
)

emerge_builtin_module(
    name = "emerge.std",
    emerge_package_name = "emerge.std",
    visibility = ["//visibility:public"],
)

emerge_builtin_module(
    name = "emerge.platform",
    emerge_package_name = "emerge.platform",
    visibility = ["//visibility:public"],
)

emerge_builtin_module(
    name = "emerge.ffi.c",
    emerge_package_name = "emerge.ffi.c",
    visibility = ["//visibility:public"],
)
