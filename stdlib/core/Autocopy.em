package emerge.core

/// A const value that the compiler can copy when a borrowed value would otherwise be captured illegally.
/// Valid captures may keep sharing the value: constness makes copying and sharing observationally equivalent.
export interface Autocopy : const Copyable {}
