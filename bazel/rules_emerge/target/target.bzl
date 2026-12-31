EmergeTarget = provider(
    doc = "identifies the Emerge target selected by Bazel platform constraints",
    fields = {
        "name": "string; the Emerge target name",
    },
)

def _selected_target_impl(ctx):
    return EmergeTarget(name = ctx.attr.target_name)

selected_target = rule(
    attrs = {
        "target_name": attr.string(
            mandatory = True,
        ),
    },
    implementation = _selected_target_impl,
)
