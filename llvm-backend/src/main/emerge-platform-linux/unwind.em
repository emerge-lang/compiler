package emerge.platform

import emerge.core.unwind.StackTraceElement
import emerge.std.collections.ArrayList
import emerge.core.range.Iterable
import emerge.ffi.c.addressOfFirst
import emerge.ffi.c.COpaquePointer
import emerge.linux.libc.write
import emerge.core.annotations.{Suppress, SideEffectInCondition}

fn collectStackTrace(nFramesToSkip: U32, includeRuntimeFrames: Bool) -> const Iterable<const StackTraceElement> {
    // the logic around the context and cursor buffers cannot be moved into emerge classes
    // the reason is that it matters very much on which stack frame unw_create_context and unw_init_local
    // are being called. They need to be called from the same stack frame. Additionally, when a function
    // returns, any unwind cursor has to have been unwound past that stackframe, otherwise unwinding will be UB

    stackList: own _ = ArrayList::<const StackTraceElement>()
    var contextBuffer = Array.new::<S8>(unwind_context_size(), 0 as S8)
    var errorCode = unw_getcontext(contextBuffer.addressOfFirst())
    if errorCode != UNWIND_ERROR_SUCCESS {
        panic("unw_getcontext errored: " + unwindErrorToString(errorCode))
    }

    var cursorBuffer = Array.new::<S8>(unwind_cursor_size(), 0 as S8)
    set errorCode = unw_init_local(cursorBuffer.addressOfFirst(), contextBuffer.addressOfFirst())
    if errorCode != UNWIND_ERROR_SUCCESS {
        panic("unw_init_local errored: " + unwindErrorToString(errorCode))
    }

    registerBuffer: mut _ = Array.new::<UWord>(1, 0 as UWord)
    var nSkipped = 0 as U32
    // only needed where libunwind doesn't know the names of functions
    var resolver: mut SourceLocationResolver? = null
    do {
        ip = unwindCursorGetInstructionPointer(cursorBuffer.addressOfFirst(), registerBuffer)
        var knownProcName = unwindCursorGetProcedureName(cursorBuffer.addressOfFirst())
        if isNull(knownProcName) {
            if isNull(resolver) {
                set resolver = SourceLocationResolver()
            }
            set knownProcName = resolveFunctionName(resolver!!, ip)
        }
        procName = knownProcName ?: UNKNOWN_FUNCTION_NAME
        if (not includeRuntimeFrames) and (procName == "main" or procName == "_emerge_main" or procName.startsWith("_emerge_main_module_")) {
            break
        }
    
        if nSkipped >= nFramesToSkip {
            stackList.append(StackTraceElement(ip, procName))
        } else {
            set nSkipped = nSkipped + 1
        }
    } while (unwindCursorTryStepUp(cursorBuffer.addressOfFirst()))

    return stackList
}

// these structures are from LLVM-20s libunwind (libunwindh.h)
// this works because right now, emerge classes have a layout identical to that of C structs
// by the virtue of using LLVM and not re-ordering class variables to save space
// this should be denoted ASAP with an attribute like rusts #[repr(C)] or another mechanism
// of telling the compiler about the desired layout of a type

// the nongnu libunwind has a good documentation of the API: https://www.nongnu.org/libunwind/docs.html

UNWIND_ERROR_SUCCESS: S32                     =  0
UNWIND_ERROR_UNSPECIFIED: S32                 = -1
UNWIND_ERROR_OOM: S32                         = -2
UNWIND_ERROR_BAD_REGISTER: S32                = -3
UNWIND_ERROR_READONLY_REGISTER: S32           = -4  // attempt to write read-only register
UNWIND_ERROR_STOP: S32                        = -5  // stop unwinding
UNWIND_ERROR_INVALID_INSTRUCTION_POINTER: S32 = -6
UNWIND_ERROR_BAD_FRAME: S32                   = -7
UNWIND_ERROR_INVALID: S32                     = -8  // unsupported operation or bad value
UNWIND_ERROR_UNSUPPORTED_VERSION: S32         = -9
UNWIND_ERROR_NO_INFO: S32                     = -10 // no unwind info found

// the register number that denotes the instruction pointer; libunwind numbers the registers per architecture
private intrinsic nothrow fn unwind_register_ip() -> S32

private nothrow fn knownUnwindErrorToStringSafe(code: S32) -> String? {
    // TODO: when/switch
    if code == UNWIND_ERROR_SUCCESS {
        return "no error"
    }

    if code == UNWIND_ERROR_UNSPECIFIED {
        return "unspecified error"
    }

    if code == UNWIND_ERROR_OOM {
        return "out of memory"
    }

    if code == UNWIND_ERROR_BAD_REGISTER {
        return "bad register number"
    }

    if code == UNWIND_ERROR_READONLY_REGISTER {
        return "attempt to write read-only register"
    }

    if code == UNWIND_ERROR_STOP {
        return "stop unwinding"
    }

    if code == UNWIND_ERROR_INVALID_INSTRUCTION_POINTER {
        return "invalid instruction pointer"
    }

    if code == UNWIND_ERROR_BAD_FRAME {
        return "bad frame"
    }

    if code == UNWIND_ERROR_INVALID {
        return "unsupported operation or bad value"
    }

    if code == UNWIND_ERROR_UNSUPPORTED_VERSION {
        return "unwind info has unsupported version"
    }

    if code == UNWIND_ERROR_NO_INFO {
        return "no unwind info found"
    }

    return null
}

private nothrow fn unwindErrorToStringSafe(code: S32) -> String {
    return knownUnwindErrorToStringSafe(code)
        ?: "unknown error"
}

private fn unwindErrorToString(code: S32) -> String {
    return knownUnwindErrorToStringSafe(code)
        ?: "unknown error"
        //?: "unknown error (code " + code.toString() + ")"
}

// constants from __libunwind_config.h
// size of unwind contexts
private intrinsic nothrow fn unwind_context_size() -> UWord
// size of unwind cursors
private intrinsic nothrow fn unwind_cursor_size() -> UWord

// initializes the context
// @param context must point to a region of at least [unwind_context_size] size
// @returns an error code
private external(C) nothrow fn unw_getcontext(context: COpaquePointer) -> S32

// initializes an unwind cursor
// @param cursor the cursor to initialize; must point to a region of at least [unwind_cursor_size] size
// @param context a cursor that was initialized with [unw_getcontext]
// @returns an error code
private external(C) nothrow fn unw_init_local(cursor: COpaquePointer, context: COpaquePointer) -> S32

// advances the cursor to the previous, less deeply nested stack frame / walks up the stack
// @param cursor a cursor previously initialized with [unw_init_local]
// @return a positive value on success, 0 if there are no more stack frames, or a negative value for an error code
private external(C) nothrow fn unw_step(cursor: COpaquePointer) -> S32

private external(C) nothrow fn unw_get_reg(cursor: COpaquePointer, register: S32, buf: COpaquePointer) -> S32

private external(C) nothrow fn unw_get_proc_name(cursor: COpaquePointer, buf: COpaquePointer, len: UWord, offp: COpaquePointer) -> S32

private external(C) nothrow fn unw_get_proc_info(cursor: COpaquePointer, buf: COpaquePointer) -> S32

// attempts to move the cursor to the next, less deeply nested tack frame
// @return true if the cursor was successfully moved, false if there are no more stack frames left
private fn unwindCursorTryStepUp(cursorPtr: COpaquePointer) -> Bool {
    errorCode = unw_step(cursorPtr)
    if errorCode == UNWIND_ERROR_STOP or errorCode == 0 {
        return false
    }

    if errorCode < 0 {
        panic("unw_step errored: " + unwindErrorToString(errorCode))
    }

    return true
}

private nothrow fn unwindCursorGetInstructionPointer(cursorPtr: COpaquePointer, borrow registerBuffer: mut Array<UWord>) -> UWord {
    errorCode = unw_get_reg(cursorPtr, unwind_register_ip(), registerBuffer.addressOfFirst())
    return registerBuffer.getOrPanic(0)
}

private UNKNOWN_FUNCTION_NAME: String = "<unknown function>"

// @return the name of the function the code at [address] belongs to, or null if it isn't known
private fn resolveFunctionName(borrow resolver: mut SourceLocationResolver, address: UWord) -> const String? {
    #[Suppress(SideEffectInCondition)]
    if not resolver.resolveFunctionName(address) {
        return null
    }

    name: own _ = Array.new::<S8>(resolver.functionNameLength, 0 as S8)
    Array.copy(resolver.functionName, 0, name, 0, resolver.functionNameLength)
    return String.fromUtf8(name)
}

// @return the name of the function belonging to the stack frame this cursor is currently pointing at, or null if
// libunwind doesn't know it. The libunwind in the android NDK never does.
private fn unwindCursorGetProcedureName(cursorPtr: COpaquePointer) -> const String? {
    var nameBuf = Array.new::<S8>(256, 0 as S8)
    offpBuf = Array.new::<UWord>(1, 0 as UWord)

    errorCode = unw_get_proc_name(cursorPtr, nameBuf.addressOfFirst(), nameBuf.size, offpBuf.addressOfFirst())
    if errorCode != UNWIND_ERROR_SUCCESS {
        return null
    }

    var actualNameLength = 0 as UWord
    while nameBuf[actualNameLength] != 0 and actualNameLength < nameBuf.size {
        set actualNameLength = actualNameLength + 1
    }

    trimmedName: own _ = Array.new::<S8>(actualNameLength, 0 as S8)
    Array.copy(nameBuf, 0, trimmedName, 0, actualNameLength)
    return String.fromUtf8(trimmedName)
}

// BEGIN code to print the stack trace during a panic. Is supposed to not do heap
// allocations, avoiding OOM problems during a panic
// this code does, by all my reasoning, not throw. However, the compiler cannot be convinced
// of that right now because some features are lacking. Hence, the functions are not all nothrow
// The token it takes to read a stack trace: which code called which, and where that code is in memory.
// It also owns the buffers the unwinder works in when a panic prints the stack trace; they are allocated when
// the collector is created, so that this still works when no memory is left.
// The runtime holds one per thread, for panics. Other code obtains one from the root.
export token class StackTraceCollector {
    registerBuffer: mut Array<UWord> = Array.new::<UWord>(1, 0 as UWord)
    backtraceContextBuffer: mut Array<S8> = Array.new::<S8>(unwind_context_size(), 0 as S8)
    backtraceCursorBuffer: mut Array<S8> = Array.new::<S8>(unwind_cursor_size(), 0 as S8)
    procedureNameBuffer: mut Array<S8> = Array.new::<S8>(256, 0 as S8)
    relativeIpBuffer: mut Array<UWord> = Array.new::<UWord>(1, 0 as UWord)
    demangler: mut NameDemangler = NameDemangler()
    sourceLocationResolver: mut SourceLocationResolver = SourceLocationResolver()

    private nothrow constructor {}

    export fn create(borrow world: read World) -> own StackTraceCollector = StackTraceCollector()
}

private intrinsic nothrow fn writeMemoryAddress(address: UWord, fd: S32)

private fn writeProcedureName(borrow collector: mut StackTraceCollector, cursorPtr: COpaquePointer, ip: UWord, fd: S32) {
    errorCode = unw_get_proc_name(cursorPtr, collector.procedureNameBuffer.addressOfFirst(), collector.procedureNameBuffer.size, collector.relativeIpBuffer.addressOfFirst())
    if errorCode == UNWIND_ERROR_SUCCESS {
        // TODO: use safe array access to enable nothrow
        var actualNameLength = 0 as UWord
        while collector.procedureNameBuffer[actualNameLength] != 0 and actualNameLength < collector.procedureNameBuffer.size {
            // TODO: use safe/modular math to enable nothrow
            set actualNameLength = actualNameLength + 1
        }
        #[Suppress(SideEffectInCondition)]
        if collector.demangler.demangle(collector.procedureNameBuffer, actualNameLength) {
            write(fd, collector.demangler.output.addressOfFirst(), collector.demangler.outputLength)
        } else {
            write(fd, collector.procedureNameBuffer.addressOfFirst(), actualNameLength)
        }
    } else {
        // TODO: use early return; currently not possible because just "return;" requires a reference to Unit
        resolver: mut _ = collector.sourceLocationResolver
        #[Suppress(SideEffectInCondition)]
        if resolver.resolveFunctionName(ip) {
            #[Suppress(SideEffectInCondition)]
            if collector.demangler.demangle(resolver.functionName, resolver.functionNameLength) {
                write(fd, collector.demangler.output.addressOfFirst(), collector.demangler.outputLength)
            } else {
                write(fd, resolver.functionName.addressOfFirst(), resolver.functionNameLength)
            }
        } else {
            write(fd, UNKNOWN_FUNCTION_NAME.utf8Data.addressOfFirst(), UNKNOWN_FUNCTION_NAME.utf8Data.size)
        }
    }
}

// prints the stack to FD_STDERR. Is effectively nothrow.
// @return whether the stack could be traced. If false, an error message will be written to FD_STDERR
fn printStackTraceToStandardError(borrow collector: mut StackTraceCollector) -> Bool {
    var errorCode = unw_getcontext(collector.backtraceContextBuffer.addressOfFirst())
    if errorCode != UNWIND_ERROR_SUCCESS {
        printError("  !! failed to backtrace; unw_getcontext errored: ")
        printError(unwindErrorToStringSafe(errorCode))
        printError("\n")
        return false
    }

    set errorCode = unw_init_local(collector.backtraceCursorBuffer.addressOfFirst(), collector.backtraceContextBuffer.addressOfFirst())
    if errorCode != UNWIND_ERROR_SUCCESS {
        printError("  !! failed to backtrace; unw_init_local errored: ")
        printError(unwindErrorToStringSafe(errorCode))
        printError("\n")
        return false
    }
    
    couldSkipSelf = unwindCursorTryStepUp(collector.backtraceCursorBuffer.addressOfFirst())
    if not couldSkipSelf {
        printError("  !! failed to backtrace; could not unw_step past the printing infrastructure frames\n")
        return false
    }

    while true {
        ip = unwindCursorGetInstructionPointer(collector.backtraceCursorBuffer.addressOfFirst(), collector.registerBuffer)
        
        printError("  at ")
        writeProcedureName(collector, collector.backtraceCursorBuffer.addressOfFirst(), ip, FD_STDERR)
        printError(" (")
        #[Suppress(SideEffectInCondition)]
        if not collector.sourceLocationResolver.writeSourceLocation(ip, FD_STDERR) {
            writeMemoryAddress(ip, FD_STDERR)
        }
        printError(")\n")
        
        hasNext = unwindCursorTryStepUp(collector.backtraceCursorBuffer.addressOfFirst())
        if not hasNext {
            break
        }
    }
    
    return true
}

// not used right now, but might come in handy when implementing actual unwinding/resume

private class UnwindProcedureInfo {
    private addressOfFirstInstruction: UWord = init
    private addressBehindLastInstruction: UWord = init
    private addressOfLanguageSpecificDataArea: UWord = init
    private addressOfPersonalityFunction: UWord = init
    private globalPointer: UWord = init

    private fn fromCursor(cursorPtr: read COpaquePointer) -> own UnwindProcedureInfo {
        // there are additional members in the struct that are not mapped here
        buf = Array.new::<UWord>(8, 0 as UWord)

        errorCode = unw_get_proc_info(cursorPtr, buf.addressOfFirst())
        if errorCode != UNWIND_ERROR_SUCCESS {
            panic("unw_get_proc_info errored: " + unwindErrorToString(errorCode))
        }

        return UnwindProcedureInfo(
            buf[0],
            buf[1],
            buf[2],
            buf[3],
            buf[4]
        )
    }
}