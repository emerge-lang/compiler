package demangling

import emerge.platform.StandardOut
import emerge.platform.StackTraceCollector
import emerge.platform.World
import emerge.platform.putDemangledNameTo
import emerge.std.io.PrintStream

class Oops : Throwable {
    constructor {
        mixin ThrowableTrait("oops")
    }
}

class Thrower {
    fn throwFrom(self, n: S32) {
        throw Oops()
    }
}

fn demangle(borrow stdout: mut PrintStream, mangledName: String) {
    putDemangledNameTo(mangledName, stdout)
    stdout.putEndOfLine()
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // names that are not mangled stay as they are
    demangle(stdout, "main")
    demangle(stdout, "$EM")
    demangle(stdout, "$EMX")

    // top level functions
    demangle(stdout, "$EMTNElistsDmain.RCEWorld")
    demangle(stdout, "$EMTRCRputDemangledNameTo8RAFString.WBC.ioKPrintStream")
    demangle(stdout, "$EMTNQemerge.linux.libcHgetErrno")
    demangle(stdout, "$EMTNElistsPassertListEquals9WBL.collectionsDList<YRACS32>9RAEArray<yB>")
    // member functions; type parameters and their references
    demangle(stdout, "$EMMWBL.collectionsGHashMapFremove4A<ICKeyJEValue>mA")
    demangle(stdout, "$EMMWBL.collectionsGHashMapJstoreEntry4A<ICKeyJEValue>.RDHMapEntry<iAjB>8RADBool")
    // package names that extend known ones
    demangle(stdout, "$EMMRCSReadFailedExceptionMsetStackTrace.RAIThrowable8WAF.rangeHIterable<YWAG.unwindQStackTraceElement>")
    // union types
    demangle(stdout, "$EMTWBC.fsJwriteBytes.RDIDirectory8RDLRelativePath9RAEArray<YRABS8>8RDICreateNew|8RDHTruncate|8RDFAppend")
    // constructors
    demangle(stdout, "$EMCRADCell")
    demangle(stdout, "$EMCWAE.hashUPolynomialRollingHash")
    // with the suffix LLVM adds to make names unique
    demangle(stdout, "$EMMWBL.collectionsGHashMapN__runtime_type.39")

    // malformed names stay as they are
    demangle(stdout, "$EMTNElistsDmai")
    demangle(stdout, "$EMTNElistsDmain.RCEWorldxyz")
    demangle(stdout, "$EMMWBL.collectionsGHashMapFremove4A<ICKeyJEValue")
    demangle(stdout, "$EMTRFDfoo")

    // the stack trace of a throwable
    collector = StackTraceCollector.create(world)
    try {
        Thrower().throwFrom(1)
    } catch e {
        stackTrace = e.getStackTrace(collector)!!
        foreach element in stackTrace {
            demangle(stdout, element.procedureName)
        }
    }
}
