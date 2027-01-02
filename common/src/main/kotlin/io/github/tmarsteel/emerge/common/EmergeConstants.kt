package io.github.tmarsteel.emerge.common


/**
 * Necessary, "magic" constants that are chosen arbitrarily
 */
data object EmergeConstants {
    data object CoreModule {
        val NAME = CanonicalElementName.Package(listOf("emerge", "core"))
        val ANY_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Any")
        val UNIT_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Unit")
        val THROWABLE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Throwable")
        val ERROR_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Error")
        val CAST_ERROR_TYPE_NAME = CanonicalElementName.BaseType(NAME, "CastError")
        val ARITHMETIC_ERROR_TYPE_NAME = CanonicalElementName.BaseType(NAME, "ArithmeticError")
        val ARRAY_INDEX_OUT_OF_BOUNDS_ERROR_TYPE_NAME = CanonicalElementName.BaseType(NAME, "ArrayIndexOutOfBoundsError")
        val LAZY_INITIALIZER_TYPE_NAME = CanonicalElementName.BaseType(NAME, "LazyInitializer")
        val LAZY_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Lazy")
        val WEAK_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Weak")
        val CELL_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Cell")
        /** every atom implements it, see `compiler.ast.AtomCode`. Not in [NAME] itself, so it isn't imported by default */
        val ATOM_TYPE_NAME = CanonicalElementName.BaseType(NAME + "atoms", "Atom")

        val BOOL_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Bool")
        val S8_TYPE_NAME = CanonicalElementName.BaseType(NAME, "S8")
        val U8_TYPE_NAME = CanonicalElementName.BaseType(NAME, "U8")
        val S16_TYPE_NAME = CanonicalElementName.BaseType(NAME, "S16")
        val U16_TYPE_NAME = CanonicalElementName.BaseType(NAME, "U16")
        val S32_TYPE_NAME = CanonicalElementName.BaseType(NAME, "S32")
        val U32_TYPE_NAME = CanonicalElementName.BaseType(NAME, "U32")
        val S64_TYPE_NAME = CanonicalElementName.BaseType(NAME, "S64")
        val U64_TYPE_NAME = CanonicalElementName.BaseType(NAME, "U64")
        val F32_TYPE_NAME = CanonicalElementName.BaseType(NAME, "F32")
        val F64_TYPE_NAME = CanonicalElementName.BaseType(NAME, "F64")
        val SWORD_TYPE_NAME = CanonicalElementName.BaseType(NAME, "SWord")
        val UWORD_TYPE_NAME = CanonicalElementName.BaseType(NAME, "UWord")
        val ARRAY_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Array")
        val STRING_TYPE_NAME = CanonicalElementName.BaseType(NAME, "String")
        val OS_STRING_TYPE_NAME = CanonicalElementName.BaseType(NAME, "OsString")
        val ANNOTATABLE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Annotatable")
        val AUTOCOPY_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Autocopy")

        /** Not in [NAME] itself, so it isn't imported by default */
        data object Annotations {
            val NAME = CoreModule.NAME + "annotations"

            val SUPPRESS_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Suppress")
            val SIDE_EFFECT_IN_CONDITION_WARNING_NAME = CanonicalElementName.BaseType(NAME, "SideEffectInCondition")
            val INFERRED_EXPORTED_TYPE_WARNING_NAME = CanonicalElementName.BaseType(NAME, "InferredExportedType")

            val CLASS_TARGET = CanonicalElementName.BaseType(NAME, "ClassTarget")
            val INTERFACE_TARGET = CanonicalElementName.BaseType(NAME, "InterfaceTarget")
            val ATOM_TARGET = CanonicalElementName.BaseType(NAME, "AtomTarget")
            val FUNCTION_TARGET = CanonicalElementName.BaseType(NAME, "FunctionTarget")
            val CONSTRUCTOR_TARGET = CanonicalElementName.BaseType(NAME, "ConstructorTarget")
            val DESTRUCTOR_TARGET = CanonicalElementName.BaseType(NAME, "DestructorTarget")
            val MEMBER_VARIABLE_TARGET = CanonicalElementName.BaseType(NAME, "MemberVariableTarget")
            val GLOBAL_VARIABLE_TARGET = CanonicalElementName.BaseType(NAME, "GlobalVariableTarget")
            val PARAMETER_TARGET = CanonicalElementName.BaseType(NAME, "ParameterTarget")
            val STATEMENT_TARGET = CanonicalElementName.BaseType(NAME, "StatementTarget")
        }

        const val COPY_FN_NAME = "copy"
        val IS_NULL_FN_NAME = CanonicalElementName.Function(NAME, "isNull")
        val BOOL_BITWISE_NOT_FN_NAME = CanonicalElementName.Function(BOOL_TYPE_NAME, "bitwiseNot")
        val BOOL_BITWISE_AND_FN_NAME = CanonicalElementName.Function(BOOL_TYPE_NAME, "bitwiseAnd")
        val BOOL_BITWISE_OR_FN_NAME = CanonicalElementName.Function(BOOL_TYPE_NAME, "bitwiseOr")
    }

    data object ReflectionModule {
        val NAME = CoreModule.NAME + "reflection"
        val REFLECTION_BASE_TYPE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "ReflectionBaseType")
        val TYPE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Type")
        val NAMED_TYPE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "NamedType")
        val INTERSECTION_TYPE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "IntersectionType")
        val UNION_TYPE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "UnionType")
        val TYPE_ARGUMENT_TYPE_NAME = CanonicalElementName.BaseType(NAME, "TypeArgument")
        val TYPE_PARAMETER_PLACEHOLDER_TYPE_NAME = CanonicalElementName.BaseType(NAME, "TypeParameterPlaceholder")
        val INTERSECTION_TEMPLATE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "IntersectionTemplate")
        val UNION_TEMPLATE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "UnionTemplate")
        val TYPE_WITH_NULLABILITY_FN_NAME = "withNullability"
        val INTERSECTION_OF_FN_NAME = CanonicalElementName.Function(NAME, "intersectionOf")
        val UNION_OF_FN_NAME = CanonicalElementName.Function(NAME, "unionOf")
        val WITH_GIVEN_MUTABILITY_FN_NAME = CanonicalElementName.Function(NAME, "withGivenMutability")
        val TYPEOF_FN_NAME = CanonicalElementName.Function(NAME, "typeOf")

        /** values of `TypeArgument.variance` */
        const val VARIANCE_INVARIANT: UByte = 0u
        const val VARIANCE_IN: UByte = 1u
        const val VARIANCE_OUT: UByte = 2u

        /** values of `NamedType.mutability` */
        const val MUTABILITY_READ: UByte = 0u
        const val MUTABILITY_MUT: UByte = 1u
        const val MUTABILITY_CONST: UByte = 2u
        const val MUTABILITY_OWN: UByte = 3u
        /** value of `TypeParameterPlaceholder.givenMutability` for a plain reference to the type parameter */
        const val PLACEHOLDER_MUTABILITY_OF_ARGUMENT: UByte = 255u

        /** values of `TypeParameterPlaceholder.nullability` */
        const val PLACEHOLDER_NULLABILITY_OF_ARGUMENT: UByte = 0u
        const val PLACEHOLDER_NULLABLE: UByte = 1u
        const val PLACEHOLDER_NOT_NULLABLE: UByte = 2u
    }

    data object UnwindModule {
        val NAME = CanonicalElementName.Package(listOf("emerge", "core", "unwind"))

        /**
         * `(borrow throwable: mut Throwable) -> Unit`; what `throw` invokes before the throwable propagates. An
         * intrinsic: the backend passes the throwable and the stack trace collector of the runtime to
         * [FILL_STACK_TRACE_WITH_COLLECTOR_FN_NAME].
         */
        val FILL_STACK_TRACE_ON_THROW_FN_NAME = CanonicalElementName.Function(NAME, "fillStackTraceOnThrow")

        /** `(borrow throwable: mut Throwable, borrow collector: read StackTraceCollector) -> Unit` */
        val FILL_STACK_TRACE_WITH_COLLECTOR_FN_NAME = CanonicalElementName.Function(NAME, "fillStackTraceUsing")
    }

    data object StdModule {
        val NAME = CanonicalElementName.Package(listOf("emerge", "std"))
        val PRINTABLE_TYPE_NAME = CanonicalElementName.BaseType(NAME, "Printable")
        val IN_MEMORY_PRINT_STREAM_TYPE_NAME = CanonicalElementName.BaseType(NAME.plus("io"), "InMemoryPrintStream")
    }

    data object PlatformModule {
        val NAME = CanonicalElementName.Package(listOf("emerge", "platform"))

        /**
         * The root token: a token class with one instance per process, which the platform module constructs and passes
         * to the main function of the program if that declares a parameter for it.
         */
        val WORLD_TYPE_NAME = CanonicalElementName.BaseType(NAME, "World")

        /** Copies the C process arguments into an owned array; called by the entry-point wrapper when requested. */
        val COPY_ARGV_FUNCTION_NAME = CanonicalElementName.Function(NAME, "copyArgv")

        /**
         * The token class it takes to read a stack trace. The runtime holds an instance per thread, for panics.
         */
        val STACK_TRACE_COLLECTOR_TYPE_NAME = CanonicalElementName.BaseType(NAME, "StackTraceCollector")
    }

    /**
     * The name of the static function the compiler adds to every `unique class`. It hands out the one instance of
     * the class; signature is `(world: mut emerge.platform.World, <constructor parameters>) -> own C?`
     */
    const val UNIQUE_CLASS_TAKE_FUNCTION_NAME = "take"

    /**
     * Identifiers the compiler generates for its own use start with this, e.g. the variable that knows whether the
     * instance of a `unique class` was handed out. The prefix is reserved: source code cannot use identifiers
     * that start with it, so code the compiler generates can use them without clashing with or being accessed
     * by the program.
     */
    const val COMPILER_INTERNAL_IDENTIFIER_PREFIX = "__"

    /**
     * the identifier to use in the initialization expression for member variables to indicate that the
     * initial value for the member variable is obtained through the constructor invocation
     *
     *     class A {
     *       var n: S32 = init
     *     }
     *     myA = A(5) // n is initialized to 5
     */
    val MAGIC_IDENTIFIER_CONSTRUCTOR_INITIALIZED_MEMBER_VARIABLE = "init"

    data object IterableContract {
        /**
         * The name of the function on `emerge.core.range.Iterable` that returns a new
         * `emerge.core.range.InputRange`; signature is `<T>(capture self: read Iterable<T>) -> own InputRange<T>`
         */
        val ITERABLE_AS_RANGE_FUNCTION_NAME = "asRange"

        /**
         * The name of the function on `emerge.core.range.InputRange` that returns the ranges
         * front value; signature is `(self) -> T`
         */
        val RANGE_FRONT_FUNCTION_NAME = "front"

        /**
         * The name of the function on `emerge.core.range.InputRange` that advances the `front`
         * pointer; signature is `(self: mut _) -> Unit`
         */
        val RANGE_POP_FRONT_FUNCTION_NAME = "popFront"

        /**
         * The canonical name of the execption type thrown from [RANGE_FRONT_FUNCTION_NAME] when the
         * range is empty.
         */
        val EMPTY_RANGE_EXCEPTION_NAME = CanonicalElementName.BaseType(
            CoreModule.NAME.plus("range"),
            "EmptyRangeException",
        )

        /**
         * The canonical name of the type that resembles something that is iterable. As per contract has
         * one type parameter: `T : Any?` which denotes the type of the elements that can be iterated over.
         */
        val ITERABLE_TYPE_NAME = CanonicalElementName.BaseType(
            CoreModule.NAME.plus("range"),
            "Iterable",
        )
    }
}