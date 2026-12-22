_ENVIRONMENT_VARIABLES = ["ANDROID_NDK_HOME", "ANDROID_NDK_ROOT"]

def _android_ndk_location_impl(repository_ctx):
    location = ""
    for variable in _ENVIRONMENT_VARIABLES:
        location = location or repository_ctx.os.environ.get(variable, "")

    repository_ctx.file("BUILD", "")
    repository_ctx.file("location.bzl", "ANDROID_NDK_HOME = {}\n".format(repr(location)))

android_ndk_location = repository_rule(
    doc = "Makes the location of the android NDK on this machine available to the rules, as ANDROID_NDK_HOME in " +
          "location.bzl; an empty string if there is none. Build actions don't see the environment variables of the " +
          "user, and declaring them here has bazel rebuild when they change.",
    implementation = _android_ndk_location_impl,
    environ = _ENVIRONMENT_VARIABLES,
    local = True,
)
