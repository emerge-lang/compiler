package emerge.core

/// A value that the compiler can copy when a borrowed value would otherwise be captured illegally.
/// This interface is declared `const` because constness makes copying and sharing observationally equivalent. If it
/// weren't, the compiler would copy mutable state, effectively adding pass-by-value semantics where the code looks like
/// it does pass-by-reference. That would be super bad UX, hence Autocopy is limited to const values.
export interface Autocopy : const Copyable {}
