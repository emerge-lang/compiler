package io.github.tmarsteel.emerge.backend.llvm.jna;

/**
 * see llvm/llvm-c/Types.h and llvm/IR/FMF.h
 */
public enum LlvmRealPredicate implements JnaEnum {
    /** always false */
    FALSE(0),
    /** ordered and equal */
    OEQ(1),
    /** ordered and greater than */
    OGT(2),
    /** ordered and greater than or equal */
    OGE(3),
    /** ordered and less than */
    OLT(4),
    /** ordered and less than or equal */
    OLE(5),
    /** ordered and not equal */
    ONE(6),
    /** ordered (no nans) */
    ORD(7),
    /** unordered or equal */
    UEQ(8),
    /** unordered or not equal */
    UNE(9),
    /** unordered or greater than */
    UGT(10),
    /** unordered or greater than or equal */
    UGE(11),
    /** unordered or less than */
    ULT(12),
    /** unordered or less than or equal */
    ULE(13),
    /** unordered (either nans) */
    UNO(14),
    /** always true */
    TRUE(15),
    ;

    private final int intValue;

    LlvmRealPredicate(int intValue) {
        this.intValue = intValue;
    }

    @Override
    public int intValue() {
        return intValue;
    }
}
