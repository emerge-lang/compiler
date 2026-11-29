package emerge.core.reflection

import emerge.platform.panic
import emerge.core.safemath.plusModulo

// whether [instance] is an object of the base type [type] or of a subtype of it. This implements `is` and `as` for
// types without type arguments. `null` is not an instance of any base type.
export nothrow fn isInstanceOf(borrow instance: Any?, borrow type: ReflectionBaseType) -> Bool {
    if isNull(instance) {
        return false
    }

    return instance.reflectionBaseType.isSubtypeOf(type)
}

// whether [instance], referred to through a reference of type [reference], is a value of [type], considering the
// base type, the type arguments and the mutability. `null` is a value of all nullable types. This implements `is`
// and `as` for all the types the other isInstanceOf doesn't handle.
//
// Objects don't know the mutability of the references to them, so it comes from [reference], the static type of the
// value that is being checked. Only its mutability is used.
export nothrow fn isInstanceOf(instance: Any?, type: const Type, reference: const Type) -> Bool {
    if isNull(instance) {
        return type.isNullable()
    }

    typeOfInstance = instance.type.withMutability(mutabilityOfReference(reference))
    return typeOfInstance.isSubtypeOf(type)
}

// @return the error that `as` throws when [instance], referred to through a reference of type [reference], is not a
// value of [type], i.e. when isInstanceOf returns false for the same arguments. The compiler generates the calls.
nothrow fn castErrorOf(instance: Any?, type: const Type, reference: const Type) -> own CastError {
    if isNull(instance) {
        return CastError(null, type)
    }

    return CastError(instance.type.withMutability(mutabilityOfReference(reference)), type)
}

// whether `null` is a value of [self]
nothrow fn isNullable(capture self: const Type) -> Bool {
    if self is NamedType {
        return self.asNamedType().nullable
    }

    if self is UnionType {
        // the components of a union are nullable iff the union is, so checking one suffices
        return self.asUnionType().components.getOrPanic(0).isNullable()
    }

    components = self.asIntersectionType().components
    var index: UWord = 0
    while index < components.size {
        if not components.getOrPanic(index).nullable {
            return false
        }
        set index = index.plusModulo(1 as UWord)
    }

    return true
}
