package emerge.platform

import emerge.std.io.PrintStream
import emerge.core.annotations.{Suppress, SideEffectInCondition}

// Puts the name of a function, as the stack trace gives it (see StackTraceElement.procedureName), to [stream].
// If it is the mangled name of an emerge function, puts the demangled form, e.g. `lists.main(mut emerge.platform.World)`
// for `$EMTNElistsDmain.RCEWorld`. Other names are put as they are.
export fn putDemangledNameTo(mangledName: String, borrow stream: mut PrintStream) {
    demangler: mut _ = NameDemangler()
    #[Suppress(SideEffectInCondition)]
    if not demangler.demangle(mangledName.utf8Data, mangledName.utf8Data.size) {
        stream.put(mangledName)
        return
    }

    demangledData: own _ = Array.new::<S8>(demangler.outputLength, 0 as S8)
    Array.copy(demangler.output, 0, demangledData, 0, demangler.outputLength)
    stream.put(String.fromUtf8(demangledData))
}

// Turns the names that the LLVM backend gives to emerge functions back into the form a human can read. The format is
// defined by Mangler.kt in the LLVM backend; the comments here refer to the functions in there.
// It doesn't allocate on the heap, so that panics can use it to print the stack trace when no memory is left: the
// memory it works in is allocated when it is constructed. That limits how long the names and the demangled forms can
// be; when a name exceeds these limits, it is not demangled.
class NameDemangler {
    // after a successful [demangle], holds the demangled name in its first [outputLength] bytes
    output: mut Array<S8> = Array.new::<S8>(2048, 0 as S8)
    var outputLength: UWord = 0
    private var outputOverflowed: Bool = false

    // position of the next byte to read from the mangled name
    private var position: UWord = 0
    // where the mangled name ends, without any suffix that LLVM added
    private var inputEnd: UWord = 0

    // the packages, base types and type parameters that the mangled name introduces, in the order it introduces them
    // the names are stored as the positions in the mangled name where their text is.
    // A package is the package at the index in [packagePrefix] (NO_INDEX if there is none), followed by its text.
    // The package indices start at N_PREDEFINED_PACKAGES, see predefinedPackageName.
    private packagePrefix: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private packageTextStart: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private packageTextLength: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private var nPackages: UWord = 0

    private baseTypePackage: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private baseTypeNameStart: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private baseTypeNameLength: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private var nBaseTypes: UWord = 0

    private typeParameterNameStart: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private typeParameterNameLength: mut Array<UWord> = Array.new::<UWord>(TABLE_CAPACITY, 0 as UWord)
    private var nTypeParameters: UWord = 0

    nothrow constructor {}

    // demangles the name in the first [inputLength] bytes of [input] into [output]
    // @return whether that is the mangled name of an emerge function. If false, [output] holds nothing of value.
    fn demangle(self: mut _, borrow input: read Array<S8>, inputLength: UWord) -> Bool {
        set self.outputLength = 0
        set self.outputOverflowed = false
        set self.position = 0
        set self.inputEnd = lengthWithoutLlvmSuffix(input, inputLength)
        set self.nPackages = 0
        set self.nBaseTypes = 0
        set self.nTypeParameters = 0

        #[Suppress(SideEffectInCondition)]
        if not self.skipPrefix(input) {
            return false
        }

        kind = self.readByte(input)
        if kind == SIGIL_TOPLEVEL_FUNCTION {
            packageIndex = self.readPackage(input)
            if packageIndex == NO_INDEX {
                return false
            }
            self.putPackageName(input, packageIndex)
            self.putString(".")
        } else if kind == SIGIL_MEMBER_FUNCTION or kind == SIGIL_CONSTRUCTOR {
            baseTypeIndex = self.readBaseType(input)
            if baseTypeIndex == NO_INDEX {
                return false
            }
            self.putBaseTypeName(input, baseTypeIndex, true)
            self.putString("::")
            if kind == SIGIL_CONSTRUCTOR {
                // the constructor has neither a name nor parameters in the mangled name
                self.putString("constructor")
                return self.position == self.inputEnd and not self.outputOverflowed
            }
        } else {
            return false
        }

        #[Suppress(SideEffectInCondition)]
        if not self.readAndPutText(input) {
            return false
        }

        self.putString("(")
        var isFirstParameter = true
        while self.position < self.inputEnd {
            if not isFirstParameter {
                self.putString(", ")
            }
            set isFirstParameter = false
            #[Suppress(SideEffectInCondition)]
            if not self.readAndPutType(input) {
                return false
            }
        }
        self.putString(")")

        return not self.outputOverflowed
    }

    private fn skipPrefix(self: mut _, borrow input: read Array<S8>) -> Bool {
        prefix = MANGLED_NAME_PREFIX.utf8Data
        if self.inputEnd < prefix.size {
            return false
        }

        while self.position < prefix.size {
            if input.getOrPanic(self.position) != prefix.getOrPanic(self.position) {
                return false
            }
            set self.position = self.position + 1
        }

        return true
    }

    // @return the byte at [position], or 0 if the name has ended. Advances [position].
    private fn readByte(self: mut _, borrow input: read Array<S8>) -> S8 {
        if self.position >= self.inputEnd {
            return 0
        }

        byte = input.getOrPanic(self.position)
        set self.position = self.position + 1
        return byte
    }

    // @return the byte at [position], or 0 if the name has ended
    private fn peekByte(self, borrow input: read Array<S8>) -> S8 {
        if self.position >= self.inputEnd {
            return 0
        }

        return input.getOrPanic(self.position)
    }

    // reads a number written by appendEncodedNumber: base 26, the least significant digit first, every digit is a
    // lower case letter except the last one, which is upper case.
    // @return the number, or NO_INDEX if the name doesn't continue with a number
    private fn readNumber(self: mut _, borrow input: read Array<S8>) -> UWord {
        var value: UWord = 0
        var digitValue: UWord = 1
        var nDigits: UWord = 0
        while nDigits < MAX_NUMBER_DIGITS {
            byte = self.readByte(input)
            if byte >= CHAR_LOWER_A and byte <= CHAR_LOWER_Z {
                set value = value + (byte - CHAR_LOWER_A).asU8().toUWord() * digitValue
            } else if byte >= CHAR_UPPER_A and byte <= CHAR_UPPER_Z {
                return value + (byte - CHAR_UPPER_A).asU8().toUWord() * digitValue
            } else {
                return NO_INDEX
            }
            set digitValue = digitValue * 26
            set nDigits = nDigits + 1
        }

        // all numbers in a name that fits into the memory of the demangler are smaller
        return NO_INDEX
    }

    // reads the length of a text written by appendLengthDelimitedText. The text starts at [position] after this.
    // @return the length of the text, or NO_INDEX if the name doesn't continue with a text
    private fn readTextLength(self: mut _, borrow input: read Array<S8>) -> UWord {
        lengthMinusOne = self.readNumber(input)
        if lengthMinusOne == NO_INDEX {
            return NO_INDEX
        }

        length = lengthMinusOne + 1
        if self.inputEnd - self.position < length {
            return NO_INDEX
        }

        return length
    }

    // reads a text written by appendLengthDelimitedText and puts it to the output
    // @return false if the name doesn't continue with a text
    private fn readAndPutText(self: mut _, borrow input: read Array<S8>) -> Bool {
        length = self.readTextLength(input)
        if length == NO_INDEX {
            return false
        }

        self.putInput(input, self.position, length)
        set self.position = self.position + length
        return true
    }

    // reads a package name written by appendPackageName
    // @return the index of the package, or NO_INDEX if the name doesn't continue with a package name
    private fn readPackage(self: mut _, borrow input: read Array<S8>) -> UWord {
        sigil = self.readByte(input)
        if sigil == SIGIL_PACKAGE_NAME_REFERENCE {
            index = self.readNumber(input)
            if index == NO_INDEX or index >= N_PREDEFINED_PACKAGES + self.nPackages {
                return NO_INDEX
            }
            return index
        }

        var prefixIndex = NO_INDEX
        if sigil == SIGIL_NEW_PACKAGE_NAME_WITH_REFERENCE_PREFIX {
            set prefixIndex = self.readNumber(input)
            if prefixIndex == NO_INDEX or prefixIndex >= N_PREDEFINED_PACKAGES + self.nPackages {
                return NO_INDEX
            }
        } else if sigil != SIGIL_NEW_PACKAGE_NAME {
            return NO_INDEX
        }

        textLength = self.readTextLength(input)
        if textLength == NO_INDEX or self.nPackages >= TABLE_CAPACITY {
            return NO_INDEX
        }

        self.packagePrefix.setOrPanic(self.nPackages, prefixIndex)
        self.packageTextStart.setOrPanic(self.nPackages, self.position)
        self.packageTextLength.setOrPanic(self.nPackages, textLength)
        set self.position = self.position + textLength
        set self.nPackages = self.nPackages + 1
        return N_PREDEFINED_PACKAGES + self.nPackages - 1
    }

    // reads a base type written by appendNonReferenceBaseType
    // @return the index of the base type, or NO_INDEX if the name doesn't continue with a base type
    private fn readBaseType(self: mut _, borrow input: read Array<S8>) -> UWord {
        packageIndex = self.readPackage(input)
        if packageIndex == NO_INDEX {
            return NO_INDEX
        }

        nameLength = self.readTextLength(input)
        if nameLength == NO_INDEX or self.nBaseTypes >= TABLE_CAPACITY {
            return NO_INDEX
        }

        self.baseTypePackage.setOrPanic(self.nBaseTypes, packageIndex)
        self.baseTypeNameStart.setOrPanic(self.nBaseTypes, self.position)
        self.baseTypeNameLength.setOrPanic(self.nBaseTypes, nameLength)
        set self.position = self.position + nameLength
        set self.nBaseTypes = self.nBaseTypes + 1
        return self.nBaseTypes - 1
    }

    // reads a type written by appendType and puts it to the output
    // @return false if the name doesn't continue with a type
    private fn readAndPutType(self: mut _, borrow input: read Array<S8>) -> Bool {
        #[Suppress(SideEffectInCondition)]
        if not self.readAndPutTypeComponent(input) {
            return false
        }

        // the components of intersection and union types
        var separator = self.peekByte(input)
        while separator == CHAR_AMPERSAND or separator == CHAR_PIPE {
            if separator == CHAR_AMPERSAND {
                self.putString(" & ")
            } else {
                self.putString(" | ")
            }
            set self.position = self.position + 1

            #[Suppress(SideEffectInCondition)]
            if not self.readAndPutTypeComponent(input) {
                return false
            }
            set separator = self.peekByte(input)
        }

        return true
    }

    // reads a type that is not an intersection or union, see readAndPutType
    private fn readAndPutTypeComponent(self: mut _, borrow input: read Array<S8>) -> Bool {
        sigilIndex = indexOfTypeSigil(self.readByte(input))
        if sigilIndex == NO_INDEX {
            return false
        }

        // the order of the sigils in TYPE_SIGILS follows from the nesting of the conditions in getTypeSigil
        isReference = sigilIndex < 32
        isTypeParameter = sigilIndex.rem(32) < 16
        self.putVariance(sigilIndex.rem(16) / 4)
        self.putMutability(sigilIndex.rem(4))

        if isTypeParameter {
            if isReference {
                typeParameterIndex = self.readNumber(input)
                if typeParameterIndex == NO_INDEX or typeParameterIndex >= self.nTypeParameters {
                    return false
                }
                self.putInput(input, self.typeParameterNameStart.getOrPanic(typeParameterIndex), self.typeParameterNameLength.getOrPanic(typeParameterIndex))
            } else {
                nameLength = self.readTextLength(input)
                if nameLength == NO_INDEX or self.nTypeParameters >= TABLE_CAPACITY {
                    return false
                }
                self.typeParameterNameStart.setOrPanic(self.nTypeParameters, self.position)
                self.typeParameterNameLength.setOrPanic(self.nTypeParameters, nameLength)
                set self.nTypeParameters = self.nTypeParameters + 1
                self.putInput(input, self.position, nameLength)
                set self.position = self.position + nameLength
            }
        } else {
            var baseTypeIndex = NO_INDEX
            if isReference {
                set baseTypeIndex = self.readNumber(input)
                if baseTypeIndex == NO_INDEX or baseTypeIndex >= self.nBaseTypes {
                    return false
                }
            } else {
                set baseTypeIndex = self.readBaseType(input)
                if baseTypeIndex == NO_INDEX {
                    return false
                }
            }
            self.putBaseTypeName(input, baseTypeIndex, false)
        }

        if self.peekByte(input) != CHAR_LESS_THAN {
            return true
        }

        // type arguments, see the IrParameterizedType case of appendType
        set self.position = self.position + 1
        self.putString("<")
        var isFirstArgument = true
        while self.peekByte(input) != CHAR_GREATER_THAN {
            if self.position >= self.inputEnd {
                return false
            }
            if not isFirstArgument {
                self.putString(", ")
            }
            set isFirstArgument = false
            #[Suppress(SideEffectInCondition)]
            if not self.readAndPutType(input) {
                return false
            }
        }
        set self.position = self.position + 1
        self.putString(">")

        return true
    }

    // @param variance 0 for in, 1 for out, 2 for invariant, 3 for a type that is not a type argument
    private fn putVariance(self: mut _, variance: UWord) {
        if variance == 0 {
            self.putString("in ")
        } else if variance == 1 {
            self.putString("out ")
        }
    }

    // @param mutability 0 for const, 1 for read, 2 for mut, 3 for own
    private fn putMutability(self: mut _, mutability: UWord) {
        if mutability == 0 {
            self.putString("const ")
        } else if mutability == 1 {
            self.putString("read ")
        } else if mutability == 2 {
            self.putString("mut ")
        } else {
            self.putString("own ")
        }
    }

    private fn putPackageName(self: mut _, borrow input: read Array<S8>, packageIndex: UWord) {
        if packageIndex < N_PREDEFINED_PACKAGES {
            self.putString(predefinedPackageName(packageIndex))
            return
        }

        tableIndex = packageIndex - N_PREDEFINED_PACKAGES
        prefixIndex = self.packagePrefix.getOrPanic(tableIndex)
        if prefixIndex != NO_INDEX {
            // the text of the package starts with the dot that separates it from the prefix
            self.putPackageName(input, prefixIndex)
        }
        self.putInput(input, self.packageTextStart.getOrPanic(tableIndex), self.packageTextLength.getOrPanic(tableIndex))
    }

    // @param alwaysQualified if false, omits the package of types in emerge.core and emerge.std, like the compiler
    // does in its messages
    private fn putBaseTypeName(self: mut _, borrow input: read Array<S8>, baseTypeIndex: UWord, alwaysQualified: Bool) {
        packageIndex = self.baseTypePackage.getOrPanic(baseTypeIndex)
        if alwaysQualified or packageIndex >= 2 {
            self.putPackageName(input, packageIndex)
            self.putString(".")
        }
        self.putInput(input, self.baseTypeNameStart.getOrPanic(baseTypeIndex), self.baseTypeNameLength.getOrPanic(baseTypeIndex))
    }

    private fn putString(self: mut _, str: String) {
        self.putInput(str.utf8Data, 0, str.utf8Data.size)
    }

    private fn putInput(self: mut _, borrow source: read Array<S8>, start: UWord, length: UWord) {
        if self.output.size - self.outputLength < length {
            set self.outputOverflowed = true
            return
        }

        Array.copy(source, start, self.output, self.outputLength, length)
        set self.outputLength = self.outputLength + length
    }
}

private MANGLED_NAME_PREFIX: String = "$EM"

// these are from Mangler.kt
private SIGIL_TOPLEVEL_FUNCTION: S8 = 0x54 // T
private SIGIL_MEMBER_FUNCTION: S8 = 0x4D // M
private SIGIL_CONSTRUCTOR: S8 = 0x43 // C
private SIGIL_NEW_PACKAGE_NAME: S8 = 0x4E // N
private SIGIL_PACKAGE_NAME_REFERENCE: S8 = 0x52 // R
private SIGIL_NEW_PACKAGE_NAME_WITH_REFERENCE_PREFIX: S8 = 0x57 // W

// all the sigils getTypeSigil can return, ordered so that the index of a sigil encodes
// whether the type is a reference (bit 5 = 0), whether it is a type parameter (bit 4 = 0),
// the variance (bits 2 and 3; in, out, invariant, not a type argument) and the mutability (bits 0 and 1; const, read, mut, own)
private TYPE_SIGILS: String = "abcdefghijklmnopqrstuvwxyz012345ABCDEFGHIJKLMNOPQRSTUVWXYZ6789._"

private CHAR_LOWER_A: S8 = 0x61
private CHAR_LOWER_Z: S8 = 0x7A
private CHAR_UPPER_A: S8 = 0x41
private CHAR_UPPER_Z: S8 = 0x5A
private CHAR_DIGIT_0: S8 = 0x30
private CHAR_DIGIT_9: S8 = 0x39
private CHAR_DOT: S8 = 0x2E
private CHAR_AMPERSAND: S8 = 0x26
private CHAR_PIPE: S8 = 0x7C
private CHAR_LESS_THAN: S8 = 0x3C
private CHAR_GREATER_THAN: S8 = 0x3E

private TABLE_CAPACITY: UWord = 64
// 26^4 is enough for all lengths and indices that fit into the memory of a NameDemangler
private MAX_NUMBER_DIGITS: UWord = 4
private NO_INDEX: UWord = 0xFFFFFFFF

// the packages that are known without being part of the mangled name, see Mangler.Context.knownPackageNames
private N_PREDEFINED_PACKAGES: UWord = 3
private fn predefinedPackageName(index: UWord) -> String {
    if index == 0 {
        return "emerge.core"
    }
    if index == 1 {
        return "emerge.std"
    }
    return "emerge.platform"
}

// @return the index of [byte] in TYPE_SIGILS, or NO_INDEX if it is not a type sigil
private fn indexOfTypeSigil(byte: S8) -> UWord {
    sigils = TYPE_SIGILS.utf8Data
    var index: UWord = 0
    while index < sigils.size {
        if sigils.getOrPanic(index) == byte {
            return index
        }
        set index = index + 1
    }

    return NO_INDEX
}

// LLVM appends a dot and a number to names that it has to make unique, e.g. $EMMRCHFooN__runtime_type.39.
// A mangled name can't end like that otherwise, because a dot only ever appears inside a text
// that is followed by more (package names).
// @return the length of the name in the first [length] bytes of [input] without that suffix
private fn lengthWithoutLlvmSuffix(borrow input: read Array<S8>, length: UWord) -> UWord {
    var index = length
    while index > 0 {
        byte = input.getOrPanic(index - 1)
        if byte == CHAR_DOT {
            return if (index < length) index - 1 else length
        }
        if byte < CHAR_DIGIT_0 or byte > CHAR_DIGIT_9 {
            return length
        }
        set index = index - 1
    }

    return length
}
