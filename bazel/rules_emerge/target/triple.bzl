# Deprecated compatibility shim for the old, misleading name. New rules should load
# //target:target.bzl and use EmergeTarget instead.

LlvmTargetTriple = provider(
    doc = "deprecated: use EmergeTarget from //target:target.bzl",
    fields = {
        "triple": "string; the Emerge target name, which is not necessarily an LLVM target triple",
    },
)

def _selected_target_triple_impl(ctx):
    return LlvmTargetTriple(triple = ctx.attr.triple)

selected_target_triple = rule(
    attrs = {
        "triple": attr.string(
            mandatory = True,
        ),
    },
    implementation = _selected_target_triple_impl,
)
