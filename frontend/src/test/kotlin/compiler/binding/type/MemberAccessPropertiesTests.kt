package compiler.compiler.binding.type

import compiler.ast.type.TypeVariance
import compiler.binding.type.BoundTypeArgument
import compiler.binding.type.BoundTypeReference
import compiler.binding.type.NullableTypeReference
import compiler.binding.type.instantiateAllParametersForWriting
import io.kotest.core.spec.style.FreeSpec

/**
 * Tests member access in generic code, on references `H<y>` where `y` refers to type parameters of `Ctx`:
 * * the type of a member read in generic code, instantiated, must be a supertype of the type of that member on the
 *   instantiated `H<y>`, which is what the code actually gets at runtime
 * * the type of a value written to a member in generic code, instantiated, must be a subtype of the type that
 *   member takes on the instantiated `H<y>`
 *
 * The individual cases should be unrolled, but that makes the tests run orders of magnitude slower.
 */
class MemberAccessPropertiesTests : MemberAccessProperties(TypeGrid.types.map { it.first })

/** [MemberAccessPropertiesTests] with the types of a [TypeSpace] as `y` */
class TypeSpaceMemberAccessTests : MemberAccessProperties(
    TypeSpace(20261128L, 300).types.map { TypeSpace.asArgument(it).source }.distinct()
)

/**
 * @param typeArguments the types `y` of the references `H<y>`, `H<out y>` and `H<in y>`
 */
abstract class MemberAccessProperties(typeArguments: List<String>) : FreeSpec({
    val swCtx = TypeGrid.swCtx

    val members = listOf(
        "X", "X?", "mut X", "read X", "const X", "X!", "mut X?",
        "Box<X>", "Box<out X>", "Box<in X?>", "Box<mut X>", "Box<X!>", "Box<X>?",
        "A & X", "A? & X", "mut A & X", "X & B", "Box<X> & B", "Box<out X>? & A?",
    ).map { it to swCtx.parseTypeIn("H", it) }

    val arguments = typeArguments.filterNot { it.startsWith("own Nothing") }
    val references = arguments.flatMap { a -> listOf("", "out ", "in ").map { v -> "H<$v$a>" } }
        .mapNotNull { r -> runCatching { r to swCtx.parseTypeIn("Ctx", r) }.getOrNull() }

    /** @return the type of a value read from a member of type [t]: `read Any?` for in-variant type arguments */
    fun read(t: BoundTypeReference): BoundTypeReference = when {
        t is BoundTypeArgument -> if (t.variance == TypeVariance.IN) swCtx.parseType("read Any?") else t.type
        t is NullableTypeReference && t.nested is BoundTypeArgument -> NullableTypeReference(read(t.nested))
        else -> t
    }

    /** @return the type of the values a member of type [t] accepts: `own Nothing` for out-variant type arguments */
    fun taken(t: BoundTypeReference): BoundTypeReference = when {
        t is BoundTypeArgument -> if (t.variance == TypeVariance.OUT) swCtx.parseType("own Nothing") else t.type
        t is NullableTypeReference && t.nested is BoundTypeArgument -> NullableTypeReference(taken(t.nested))
        else -> t
    }

    "there are references" {
        check(references.size > 100) { references.size }
    }

    "the type read in generic code, instantiated, is a supertype of the type read at runtime" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            references.flatMap { (refStr, ref) ->
                val runtimeRef = runCatching { ref.instantiateAllParameters(bindings) }.getOrNull()
                    ?: return@flatMap listOf("in $ctxStr: $refStr threw")
                members.mapNotNull { (memberStr, member) ->
                    try {
                        val static = read(member.instantiateAllParameters(ref.inherentTypeBindings)).instantiateAllParameters(bindings)
                        val runtime = read(member.instantiateAllParameters(runtimeRef.inherentTypeBindings))
                        "in $ctxStr: $memberStr of $refStr reads $runtime at runtime, which is not a subtype of $static"
                            .takeUnless { runtime.isSubtypeOf(static) }
                    } catch (e: Exception) {
                        "in $ctxStr: $memberStr of $refStr: ${e::class.simpleName} ${e.message}"
                    }
                }
            }
        }.shouldBeNone()
    }

    // overrides rely on this: the inherited parameter and return types, instantiated first with the supertype arguments
    // of the class and then with the type arguments of the object, must be the same as when instantiated once with the
    // instantiated supertype arguments, which is how the call sees them
    "instantiating twice is instantiating once with the bindings instantiated" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            references.filter { (refStr, _) -> !refStr.startsWith("H<in ") && !refStr.startsWith("H<out ") }.flatMap { (refStr, ref) ->
                val runtimeRef = ref.instantiateAllParameters(bindings)
                members.mapNotNull { (memberStr, member) ->
                    try {
                        val twice = member.instantiateAllParameters(ref.inherentTypeBindings).instantiateAllParameters(bindings)
                        val once = member.instantiateAllParameters(runtimeRef.inherentTypeBindings)
                        "in $ctxStr: $memberStr of $refStr is $twice instantiated twice, $once once"
                            .takeUnless { twice.isSubtypeOf(once) && once.isSubtypeOf(twice) }
                    } catch (e: Exception) {
                        "in $ctxStr: $memberStr of $refStr: ${e::class.simpleName} ${e.message}"
                    }
                }
            }
        }.shouldBeNone()
    }

    "the type written in generic code, instantiated, is a subtype of the type written at runtime" {
        TypeGrid.instantiations.flatMap { (ctxStr, bindings) ->
            references.flatMap { (refStr, ref) ->
                val runtimeRef = ref.instantiateAllParameters(bindings)
                members.mapNotNull { (memberStr, member) ->
                    try {
                        val static = taken(member.instantiateAllParametersForWriting(ref.inherentTypeBindings)).instantiateAllParameters(bindings)
                        val runtime = taken(member.instantiateAllParametersForWriting(runtimeRef.inherentTypeBindings))
                        "in $ctxStr: $memberStr of $refStr takes $static, but only $runtime at runtime"
                            .takeUnless { static.isSubtypeOf(runtime) }
                    } catch (e: Exception) {
                        "in $ctxStr: $memberStr of $refStr: ${e::class.simpleName} ${e.message}"
                    }
                }
            }
        }.shouldBeNone()
    }
})
