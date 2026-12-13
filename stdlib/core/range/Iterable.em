package emerge.core.range

export interface Iterable<T> {
    export fn asRange(capture self) -> mut InputRange<T>
}