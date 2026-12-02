package emerge.core

export interface Copyable {
    export fn copy<S : Copyable>(self: S) -> S
}