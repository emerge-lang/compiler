package io.github.tmarsteel.emerge.backend.llvm.jna;

public enum LlvmVisibility implements JnaEnum {
    /** The symbol is visible outside of the executable or shared object that it is linked into */
    DEFAULT,
    /** The symbol is visible to other object files, but not outside of the executable they get linked into */
    HIDDEN,
    PROTECTED,
    ;

    @Override
    public int intValue() {
        return ordinal();
    }
}
