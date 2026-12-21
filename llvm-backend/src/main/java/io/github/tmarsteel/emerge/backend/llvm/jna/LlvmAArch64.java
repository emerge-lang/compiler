package io.github.tmarsteel.emerge.backend.llvm.jna;

import com.sun.jna.Native;

/**
 * The functions that register LLVMs AArch64 target, which only exist in an LLVM built with that target.
 * They are kept out of {@link Llvm} because JNA binds all native methods of a class at once, so declaring them
 * there would make every LLVM build without AArch64 unusable, including for the other targets.
 */
public class LlvmAArch64 {
    private volatile static boolean registered = false;

    /**
     * Binds this classes functions to the LLVM library {@link Llvm#loadNativeLibrary} has loaded.
     *
     * @throws UnsatisfiedLinkError if that LLVM was built without the AArch64 target
     */
    public static void loadNativeLibrary() {
        synchronized (LlvmAArch64.class) {
            if (registered) {
                return;
            }
            Native.register(LlvmAArch64.class, Llvm.nativeLibrary());
            registered = true;
        }
    }

    /** see Target.h */
    public static native void LLVMInitializeAArch64TargetInfo();

    /** see Target.h */
    public static native void LLVMInitializeAArch64Target();

    /** see Target.h */
    public static native void LLVMInitializeAArch64TargetMC();

    /** see Target.h */
    public static native void LLVMInitializeAArch64AsmPrinter();

    /** see Target.h */
    public static native void LLVMInitializeAArch64AsmParser();
}
