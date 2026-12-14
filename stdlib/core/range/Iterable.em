package emerge.core.range

export interface Iterable<T> {
    // the elements, as they are read through self
    export fn asRange<^m>(capture self: ^m _) -> mut InputRange<^m T>
}