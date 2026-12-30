package emerge.platform

import emerge.ffi.c.addressOfFirst
import emerge.ffi.c.COpaquePointer
import emerge.linux.libc.AT_FDCWD
import emerge.linux.libc.AT_PHDR
import emerge.linux.libc.O_CLOEXEC
import emerge.linux.libc.O_RDONLY
import emerge.linux.libc.closeFd
import emerge.linux.libc.getauxval
import emerge.linux.libc.openat
import emerge.linux.libc.pread
import emerge.linux.libc.write
import emerge.std.io.PrintStream
import emerge.core.annotations.{Suppress, SideEffectInCondition}

// Puts the location in the source code that the code at [address] was compiled from to [stream], e.g. `main.em:17`,
// for the addresses that the stack trace gives (see StackTraceElement.address).
// If that isn't known, puts the address in hex.
export fn putSourceLocationTo(address: UWord, borrow stream: mut PrintStream) {
    resolver: mut _ = SourceLocationResolver()
    #[Suppress(SideEffectInCondition)]
    if not resolver.resolve(address) {
        putHexAddressTo(address, stream)
        return
    }

    fileNameData: own _ = Array.new::<S8>(resolver.fileNameLength, 0 as S8)
    Array.copy(resolver.fileName, 0, fileNameData, 0, resolver.fileNameLength)
    stream.put(String.fromUtf8(fileNameData))
    stream.put(":")
    resolver.lineNumber.printTo(stream)
}

private fn putHexAddressTo(address: UWord, borrow stream: mut PrintStream) {
    hexDigits = HEX_DIGITS.utf8Data
    text: own _ = Array.new::<S8>(18, 0 as S8)
    text.setOrPanic(0, CHAR_DIGIT_0)
    text.setOrPanic(1, CHAR_LOWER_X)
    var remaining = address
    var index: UWord = 17
    while index >= 2 {
        text.setOrPanic(index, hexDigits.getOrPanic(remaining.bitwiseAnd(0xF)))
        set remaining = remaining.logicalBitShiftRight(4)
        set index = index - 1
    }
    stream.put(String.fromUtf8(text))
}

// Finds out which line of which source file the code at an address was compiled from. It reads the DWARF line
// tables (.debug_line) that the LLVM backend puts into every executable, in version 4 (see "Dwarf Version" in
// EmergeLlvmContext.kt). The format is described in chapter 6.2 of the DWARF 4 standard, https://dwarfstd.org.
// It doesn't allocate on the heap, so that panics can use it to print the stack trace when no memory is left: the
// memory it works in is allocated when it is constructed. It reads the executable from the path that
// the loader knows, or else through /proc/self/exe.
class SourceLocationResolver {
    // after a successful [resolve], holds the name of the source file, without directories, in its first
    // [fileNameLength] bytes
    fileName: mut Array<S8> = Array.new::<S8>(256, 0 as S8)
    var fileNameLength: UWord = 0
    // after a successful [resolve], the line number, starting at 1
    var lineNumber: UWord = 0
    // after a successful [resolveFunctionName], holds the name of the function in its first [functionNameLength] bytes
    functionName: mut Array<S8> = Array.new::<S8>(256, 0 as S8)
    var functionNameLength: UWord = 0

    // EXECUTABLE_PATH, terminated by a NUL byte for openat(). Not a CString: creating one allocates.
    private executablePath: mut Array<S8> = Array.new::<S8>(32, 0 as S8)
    private var fd: S32 = -1
    // what the loader knows about the executable, see [locateExecutableThroughLoader]; asked for once
    private loaderInfo: mut Array<UWord> = Array.new::<UWord>(4, 0 as UWord)
    private var loaderAsked: Bool = false
    private var loaderKnowsExecutable: Bool = false

    // the bytes of the executable starting at [windowStart], [windowLength] of them
    private window: mut Array<S8> = Array.new::<S8>(65536, 0 as S8)
    private var windowStart: UWord = 0
    private var windowLength: UWord = 0
    // the offset in the executable of the next byte to read
    private var position: UWord = 0
    // whether reading failed, e.g. past the end of the executable. Reads return 0 from then on.
    private var readFailed: Bool = false

    // these are found once, the first time [resolve] runs
    private var executableInspected: Bool = false
    private var executableUsable: Bool = false
    // offsets of the .debug_line section in the executable; both are 0 if there is none
    private var debugLineStart: UWord = 0
    private var debugLineEnd: UWord = 0
    // offsets of the symbol table in the executable; both are 0 if there is none
    private var symbolsStart: UWord = 0
    private var symbolsEnd: UWord = 0
    // the offset in the executable of the section that holds the names of the symbols
    private var symbolNamesOffset: UWord = 0
    // the difference between where the executable is in memory and the addresses in it, non-zero for PIEs
    private var loadBias: UWord = 0

    // from the header of the line program that is being read
    private var minimumInstructionLength: UWord = 0
    private var lineBase: SWord = 0
    private var lineRange: UWord = 0
    private var opcodeBase: UWord = 0
    private standardOpcodeLengths: mut Array<UWord> = Array.new::<UWord>(256, 0 as UWord)
    private var fileNamesStart: UWord = 0

    // to write the line number in [writeSourceLocation]
    private digits: mut Array<S8> = Array.new::<S8>(20, 0 as S8)

    nothrow constructor {}

    // finds the source location of the code at [address], an address as the stack trace gives it: the address of
    // the instruction that execution returns to, after the call
    // @return whether the location is known. If true, it is in [fileName], [fileNameLength] and [lineNumber].
    fn resolve(self: mut _, address: UWord) -> Bool {
        #[Suppress(SideEffectInCondition)]
        if not self.openExecutable() {
            return false
        }

        var found = false
        if self.executableUsable {
            set found = self.findInLinePrograms(address)
        }

        self.closeExecutable()
        return found
    }

    // finds the name of the function that the code at [address] belongs to, an address as the stack trace gives it.
    // Only knows the functions in the executable, not those in shared libraries.
    // @return whether the name is known. If true, it is in [functionName] and [functionNameLength].
    fn resolveFunctionName(self: mut _, address: UWord) -> Bool {
        #[Suppress(SideEffectInCondition)]
        if not self.openExecutable() {
            return false
        }

        var found = false
        if self.executableUsable {
            set found = self.findInSymbols(address)
        }

        self.closeExecutable()
        return found
    }

    // writes the source location of the code at [address] to the file descriptor [fd], as `file.em:17`.
    // @return whether the location is known. If false, nothing was written.
    fn writeSourceLocation(self: mut _, address: UWord, fd: S32) -> Bool {
        #[Suppress(SideEffectInCondition)]
        if not self.resolve(address) {
            return false
        }

        write(fd, self.fileName.addressOfFirst(), self.fileNameLength)
        colon = ":"
        write(fd, colon.utf8Data.addressOfFirst(), colon.utf8Data.size)

        decimalDigits = DECIMAL_DIGITS.utf8Data
        var divisor: UWord = 1
        while self.lineNumber / divisor >= 10 {
            set divisor = divisor * 10
        }
        var nDigits: UWord = 0
        while divisor > 0 {
            self.digits.setOrPanic(nDigits, decimalDigits.getOrPanic((self.lineNumber / divisor).rem(10)))
            set nDigits = nDigits + 1
            set divisor = divisor / 10
        }
        write(fd, self.digits.addressOfFirst(), nDigits)

        return true
    }

    private fn openExecutable(self: mut _) -> Bool {
        if not self.loaderAsked {
            set self.loaderKnowsExecutable = locateExecutableThroughLoader(self.loaderInfo.addressOfFirst())
            set self.loaderAsked = true
        }

        if self.loaderKnowsExecutable {
            set self.fd = openat(AT_FDCWD, executablePathFromLoader(self.loaderInfo.addressOfFirst()), O_RDONLY.bitwiseOr(O_CLOEXEC), 0)
        } else {
            pathData = EXECUTABLE_PATH.utf8Data
            Array.copy(pathData, 0, self.executablePath, 0, pathData.size)
            self.executablePath.setOrPanic(pathData.size, 0 as S8)

            set self.fd = openat(AT_FDCWD, self.executablePath.addressOfFirst(), O_RDONLY.bitwiseOr(O_CLOEXEC), 0)
        }
        set self.windowLength = 0
        set self.readFailed = false
        if self.fd < 0 {
            return false
        }

        if not self.executableInspected {
            set self.executableUsable = self.inspectExecutable()
            set self.executableInspected = true
        }
        return true
    }

    private fn closeExecutable(self: mut _) {
        closeFd(self.fd)
        set self.fd = -1
    }

    // reads the ELF headers: finds .debug_line, the symbol table and the load bias
    // @return whether addresses can be looked up in the executable
    private fn inspectExecutable(self: mut _) -> Bool {
        self.seek(0)
        magic = self.readU32()
        elfClass = self.readU8()
        dataEncoding = self.readU8()
        if magic != ELF_MAGIC or elfClass != ELF_CLASS_64 or dataEncoding != ELF_DATA_LITTLE_ENDIAN {
            return false
        }

        self.seek(16)
        fileType = self.readU16()
        self.seek(32)
        programHeadersOffset = self.readU64()
        sectionHeadersOffset = self.readU64()
        self.seek(54)
        programHeaderSize = self.readU16()
        nProgramHeaders = self.readU16()
        sectionHeaderSize = self.readU16()
        nSectionHeaders = self.readU16()
        sectionNamesIndex = self.readU16()
        if self.readFailed {
            return false
        }

        // the section that holds the names of the sections
        self.seek(sectionHeadersOffset + sectionNamesIndex * sectionHeaderSize + SECTION_HEADER_OFFSET_OFFSET)
        sectionNamesOffset = self.readU64()

        var index: UWord = 0
        while index < nSectionHeaders {
            headerOffset = sectionHeadersOffset + index * sectionHeaderSize
            self.seek(headerOffset)
            nameOffset = self.readU32()
            sectionType = self.readU32()
            if sectionType == SECTION_TYPE_SYMBOL_TABLE {
                self.seek(headerOffset + SECTION_HEADER_OFFSET_OFFSET)
                symbolsOffset = self.readU64()
                symbolsSize = self.readU64()
                // sh_link: the index of the section with the names
                symbolNamesIndex = self.readU32()
                self.seek(sectionHeadersOffset + symbolNamesIndex * sectionHeaderSize + SECTION_HEADER_OFFSET_OFFSET)
                set self.symbolNamesOffset = self.readU64()
                set self.symbolsStart = symbolsOffset
                set self.symbolsEnd = symbolsOffset + symbolsSize
            }
            #[Suppress(SideEffectInCondition)]
            if self.hasNameAt(sectionNamesOffset + nameOffset, DEBUG_LINE_SECTION_NAME) {
                self.seek(headerOffset + SECTION_HEADER_OFFSET_OFFSET)
                sectionOffset = self.readU64()
                sectionSize = self.readU64()
                set self.debugLineStart = sectionOffset
                set self.debugLineEnd = sectionOffset + sectionSize
            }
            set index = index + 1
        }
        if self.readFailed {
            return false
        }

        if fileType == ELF_TYPE_EXECUTABLE {
            set self.loadBias = 0
            return true
        }
        if fileType == ELF_TYPE_SHARED_OBJECT {
            // a position independent executable
            return self.findLoadBias(programHeadersOffset, programHeaderSize, nProgramHeaders)
        }

        return false
    }

    // finds the load bias by comparing where the program headers are in memory to their address in the executable
    private fn findLoadBias(self: mut _, programHeadersOffset: UWord, programHeaderSize: UWord, nProgramHeaders: UWord) -> Bool {
        var programHeadersAddressInMemory = getauxval(AT_PHDR)
        if self.loaderKnowsExecutable {
            // the ELF header is at the very start of what is loaded
            set programHeadersAddressInMemory = self.loaderInfo.getOrPanic(1) + programHeadersOffset
        }
        if programHeadersAddressInMemory == 0 {
            return false
        }

        var programHeadersAddress: UWord = 0
        var foundAddress = false
        var index: UWord = 0
        while index < nProgramHeaders {
            headerOffset = programHeadersOffset + index * programHeaderSize
            self.seek(headerOffset)
            segmentType = self.readU32()
            self.seek(headerOffset + PROGRAM_HEADER_OFFSET_OFFSET)
            segmentOffset = self.readU64()
            segmentAddress = self.readU64()
            self.seek(headerOffset + PROGRAM_HEADER_FILE_SIZE_OFFSET)
            segmentSizeInFile = self.readU64()

            if segmentType == SEGMENT_TYPE_PROGRAM_HEADERS {
                // the most direct source, takes precedence over a load segment
                set programHeadersAddress = segmentAddress
                set foundAddress = true
                set index = nProgramHeaders
            } else {
                if segmentType == SEGMENT_TYPE_LOAD and not foundAddress and segmentOffset <= programHeadersOffset {
                    if programHeadersOffset - segmentOffset < segmentSizeInFile {
                        set programHeadersAddress = segmentAddress + (programHeadersOffset - segmentOffset)
                        set foundAddress = true
                    }
                }
                set index = index + 1
            }
        }

        if not foundAddress or self.readFailed or programHeadersAddressInMemory < programHeadersAddress {
            return false
        }

        set self.loadBias = programHeadersAddressInMemory - programHeadersAddress
        return true
    }

    // @return whether the NUL-terminated string at [offset] in the executable is [name]
    private fn hasNameAt(self: mut _, offset: UWord, name: String) -> Bool {
        self.seek(offset)
        nameData = name.utf8Data
        var index: UWord = 0
        while index < nameData.size {
            byte = self.readByte()
            if byte != nameData.getOrPanic(index) {
                return false
            }
            set index = index + 1
        }

        terminator = self.readByte()
        return terminator == 0
    }

    private fn findInSymbols(self: mut _, address: UWord) -> Bool {
        if address <= self.loadBias {
            return false
        }
        // the address after the call; the one before it is part of the call instruction
        target = address - self.loadBias - 1

        var symbolOffset = self.symbolsStart
        while symbolOffset < self.symbolsEnd and not self.readFailed {
            self.seek(symbolOffset)
            nameOffset = self.readU32()
            symbolInfo = self.readU8()
            if symbolInfo.bitwiseAnd(0xF) == SYMBOL_TYPE_FUNCTION {
                self.seek(symbolOffset + SYMBOL_VALUE_OFFSET)
                functionStart = self.readU64()
                functionSize = self.readU64()
                if functionStart <= target and target - functionStart < functionSize {
                    return self.readFunctionName(self.symbolNamesOffset + nameOffset)
                }
            }
            set symbolOffset = symbolOffset + SYMBOL_SIZE
        }

        return false
    }

    // reads the NUL-terminated string at [offset] into [functionName]; cuts it off if it is too long
    private fn readFunctionName(self: mut _, offset: UWord) -> Bool {
        self.seek(offset)
        set self.functionNameLength = 0
        var byte = self.readByte()
        while byte != 0 and self.functionNameLength < self.functionName.size {
            self.functionName.setOrPanic(self.functionNameLength, byte)
            set self.functionNameLength = self.functionNameLength + 1
            set byte = self.readByte()
        }

        return self.functionNameLength > 0 and not self.readFailed
    }

    private fn findInLinePrograms(self: mut _, address: UWord) -> Bool {
        if address <= self.loadBias {
            return false
        }
        // the address after the call; the one before it is part of the call instruction
        target = address - self.loadBias - 1

        var unitStart = self.debugLineStart
        while unitStart < self.debugLineEnd and not self.readFailed {
            self.seek(unitStart)
            var unitLength = self.readU32()
            var isDwarf64 = false
            if unitLength >= 0xFFFFFFF0 {
                if unitLength != 0xFFFFFFFF {
                    // reserved values
                    return false
                }
                set isDwarf64 = true
                set unitLength = self.readU64()
            }
            if unitLength > self.debugLineEnd - self.position {
                return false
            }
            unitEnd = self.position + unitLength

            // other versions and 64-bit DWARF come from linked objects that were not compiled from emerge code
            version = self.readU16()
            if not isDwarf64 and version == 4 {
                #[Suppress(SideEffectInCondition)]
                if self.readLineProgramHeader(unitEnd) {
                    #[Suppress(SideEffectInCondition)]
                    if self.runLineProgram(target, unitEnd) {
                        return true
                    }
                }
            }

            set unitStart = unitEnd
        }

        return false
    }

    // reads the header of a version 4 line program, after the version
    // @return whether the line program can be run. If true, [position] is where its opcodes start.
    private fn readLineProgramHeader(self: mut _, unitEnd: UWord) -> Bool {
        headerLength = self.readU32()
        if headerLength > unitEnd - self.position {
            return false
        }
        programStart = self.position + headerLength

        set self.minimumInstructionLength = self.readU8()
        maximumOperationsPerInstruction = self.readU8()
        // default_is_stmt; which rows are statements doesn't matter here
        self.seek(self.position + 1)
        set self.lineBase = self.readByte().toSWord()
        set self.lineRange = self.readU8()
        set self.opcodeBase = self.readU8()
        if maximumOperationsPerInstruction != 1 or self.lineRange == 0 or self.opcodeBase == 0 {
            return false
        }

        var opcode: UWord = 1
        while opcode < self.opcodeBase {
            self.standardOpcodeLengths.setOrPanic(opcode, self.readU8())
            set opcode = opcode + 1
        }

        // include_directories, a list of strings that ends with an empty one
        var firstByte = self.readByte()
        while firstByte != 0 {
            self.skipString()
            set firstByte = self.readByte()
        }

        set self.fileNamesStart = self.position
        self.seek(programStart)
        return not self.readFailed
    }

    // runs the line program that starts at [position] until [unitEnd]
    // @return whether it has a row for [target]. If true, the location is in [fileName] and [lineNumber].
    private fn runLineProgram(self: mut _, target: UWord, unitEnd: UWord) -> Bool {
        var address: UWord = 0
        var file: UWord = 1
        var line: SWord = 1

        // the rows in a sequence have ascending addresses. The previous one covers [target] if [target] is
        // between its address and that of the next.
        var hasPreviousRow = false
        var previousAddress: UWord = 0
        var previousFile: UWord = 0
        var previousLine: SWord = 0

        while self.position < unitEnd and not self.readFailed {
            opcode = self.readU8()
            var appendsRow = false
            var endsSequence = false

            if opcode >= self.opcodeBase {
                // special opcode
                adjustedOpcode = opcode - self.opcodeBase
                set address = address + (adjustedOpcode / self.lineRange) * self.minimumInstructionLength
                set line = line + self.lineBase + adjustedOpcode.rem(self.lineRange).asSWord()
                set appendsRow = true
            } else if opcode == 0 {
                // extended opcode
                length = self.readUleb128()
                if length > unitEnd - self.position {
                    return false
                }
                extendedOpcodeEnd = self.position + length
                extendedOpcode = self.readU8()
                if extendedOpcode == DW_LNE_END_SEQUENCE {
                    set appendsRow = true
                    set endsSequence = true
                } else if extendedOpcode == DW_LNE_SET_ADDRESS {
                    set address = self.readU64()
                }
                // DW_LNE_define_file isn't supported, the LLVM backend doesn't use it. Rows that refer to such
                // files aren't found in readFileName.
                self.seek(extendedOpcodeEnd)
            } else if opcode == DW_LNS_COPY {
                set appendsRow = true
            } else if opcode == DW_LNS_ADVANCE_PC {
                set address = address + self.readUleb128() * self.minimumInstructionLength
            } else if opcode == DW_LNS_ADVANCE_LINE {
                set line = line + self.readSleb128()
            } else if opcode == DW_LNS_SET_FILE {
                set file = self.readUleb128()
            } else if opcode == DW_LNS_CONST_ADD_PC {
                set address = address + ((255 - self.opcodeBase) / self.lineRange) * self.minimumInstructionLength
            } else if opcode == DW_LNS_FIXED_ADVANCE_PC {
                set address = address + self.readU16()
            } else {
                // all other standard opcodes only change registers that don't matter here
                var nOperands = self.standardOpcodeLengths.getOrPanic(opcode)
                while nOperands > 0 {
                    self.readUleb128()
                    set nOperands = nOperands - 1
                }
            }

            if appendsRow {
                if hasPreviousRow and previousAddress <= target and target < address {
                    return self.setLocation(previousFile, previousLine)
                }

                if endsSequence {
                    set hasPreviousRow = false
                    set address = 0
                    set file = 1
                    set line = 1
                } else {
                    set hasPreviousRow = true
                    set previousAddress = address
                    set previousFile = file
                    set previousLine = line
                }
            }
        }

        return false
    }

    private fn setLocation(self: mut _, file: UWord, line: SWord) -> Bool {
        // line 0 is code that has no source location, e.g. code the compiler generated
        if line <= 0 {
            return false
        }

        set self.lineNumber = line.asUWord()
        return self.readFileName(file)
    }

    // reads the name of the [file]th entry of the file_names of the line program into [fileName]
    private fn readFileName(self: mut _, file: UWord) -> Bool {
        // in version 4, the files are numbered from 1
        if file == 0 {
            return false
        }

        self.seek(self.fileNamesStart)
        var index: UWord = 1
        while index < file {
            firstByte = self.readByte()
            if firstByte == 0 {
                // the list ended
                return false
            }
            self.skipString()
            // directory index, modification time, length
            self.readUleb128()
            self.readUleb128()
            self.readUleb128()
            set index = index + 1
        }

        set self.fileNameLength = 0
        var byte = self.readByte()
        if byte == 0 {
            return false
        }
        while byte != 0 {
            if byte == CHAR_SLASH {
                set self.fileNameLength = 0
            } else {
                if self.fileNameLength >= self.fileName.size {
                    return false
                }
                self.fileName.setOrPanic(self.fileNameLength, byte)
                set self.fileNameLength = self.fileNameLength + 1
            }
            set byte = self.readByte()
        }

        return not self.readFailed
    }

    private fn seek(self: mut _, offset: UWord) {
        set self.position = offset
    }

    // @return the byte at [position], or 0 if it can't be read. Advances [position].
    private fn readByte(self: mut _) -> S8 {
        if self.position < self.windowStart or self.position - self.windowStart >= self.windowLength {
            #[Suppress(SideEffectInCondition)]
            if not self.fillWindow() {
                return 0
            }
        }

        byte = self.window.getOrPanic(self.position - self.windowStart)
        set self.position = self.position + 1
        return byte
    }

    private fn fillWindow(self: mut _) -> Bool {
        if self.readFailed {
            return false
        }

        nBytesRead = pread(self.fd, self.window.addressOfFirst(), self.window.size, self.position.toSWordLossy())
        if nBytesRead <= 0 {
            set self.readFailed = true
            set self.windowLength = 0
            return false
        }

        set self.windowStart = self.position
        set self.windowLength = nBytesRead.toUWordLossy()
        return true
    }

    private fn readU8(self: mut _) -> UWord = self.readByte().toU8Lossy().toUWord()

    // the values in ELF and DWARF are little endian
    private fn readU16(self: mut _) -> UWord {
        low = self.readU8()
        high = self.readU8()
        return low.bitwiseOr(high.bitShiftLeft(8))
    }

    private fn readU32(self: mut _) -> UWord {
        low = self.readU16()
        high = self.readU16()
        return low.bitwiseOr(high.bitShiftLeft(16))
    }

    private fn readU64(self: mut _) -> UWord {
        low = self.readU32()
        high = self.readU32()
        return low.bitwiseOr(high.bitShiftLeft(32))
    }

    private fn readUleb128(self: mut _) -> UWord {
        var value: UWord = 0
        var shift: U8 = 0
        var byte: UWord = 0x80
        while byte.bitwiseAnd(0x80) != 0 {
            set byte = self.readU8()
            if shift < 64 {
                set value = value.bitwiseOr(byte.bitwiseAnd(0x7F).bitShiftLeft(shift))
                set shift = shift + 7
            }
        }

        return value
    }

    private fn readSleb128(self: mut _) -> SWord {
        var value: UWord = 0
        var shift: U8 = 0
        var byte: UWord = 0x80
        while byte.bitwiseAnd(0x80) != 0 {
            set byte = self.readU8()
            if shift < 64 {
                set value = value.bitwiseOr(byte.bitwiseAnd(0x7F).bitShiftLeft(shift))
                set shift = shift + 7
            }
        }

        if shift < 64 and byte.bitwiseAnd(0x40) != 0 {
            // negative; extend the sign
            set value = value.bitwiseOr(UWord.max().bitShiftLeft(shift))
        }

        return value.toSWordLossy()
    }

    // skips the rest of a NUL-terminated string
    private fn skipString(self: mut _) {
        var byte = self.readByte()
        while byte != 0 {
            set byte = self.readByte()
        }
    }
}

// Asks the loader where the executable is. Needed on android, where /proc/self/exe is the loader if the program was
// started through it, as Termux does. The other targets always return false: glibc only knows argv[0].
// @param info gets a Dl_info as of dlfcn.h, four words: the first is the address of the path, the second the address
// the executable is loaded at
private intrinsic nothrow fn locateExecutableThroughLoader(info: COpaquePointer) -> Bool

// @param info as filled by [locateExecutableThroughLoader]
private intrinsic nothrow fn executablePathFromLoader(info: COpaquePointer) -> COpaquePointer

private EXECUTABLE_PATH: String = "/proc/self/exe"
private DEBUG_LINE_SECTION_NAME: String = ".debug_line"
private DECIMAL_DIGITS: String = "0123456789"
private HEX_DIGITS: String = "0123456789abcdef"

private CHAR_DIGIT_0: S8 = 0x30
private CHAR_LOWER_X: S8 = 0x78
private CHAR_SLASH: S8 = 0x2F

// see the ELF specification and elf.h
private ELF_MAGIC: UWord = 0x464C457F
private ELF_CLASS_64: UWord = 2
private ELF_DATA_LITTLE_ENDIAN: UWord = 1
private ELF_TYPE_EXECUTABLE: UWord = 2
private ELF_TYPE_SHARED_OBJECT: UWord = 3
// offset of sh_offset in a section header; sh_size follows it
private SECTION_HEADER_OFFSET_OFFSET: UWord = 24
private SECTION_TYPE_SYMBOL_TABLE: UWord = 2
// size of an entry in the symbol table, and the offset of st_value in it; st_size follows it
private SYMBOL_SIZE: UWord = 24
private SYMBOL_VALUE_OFFSET: UWord = 8
private SYMBOL_TYPE_FUNCTION: UWord = 2
// offset of p_offset in a program header; p_vaddr follows it
private PROGRAM_HEADER_OFFSET_OFFSET: UWord = 8
// offset of p_filesz in a program header
private PROGRAM_HEADER_FILE_SIZE_OFFSET: UWord = 32
private SEGMENT_TYPE_LOAD: UWord = 1
private SEGMENT_TYPE_PROGRAM_HEADERS: UWord = 6

// see the DWARF 4 standard, 7.21
private DW_LNS_COPY: UWord = 1
private DW_LNS_ADVANCE_PC: UWord = 2
private DW_LNS_ADVANCE_LINE: UWord = 3
private DW_LNS_SET_FILE: UWord = 4
private DW_LNS_CONST_ADD_PC: UWord = 8
private DW_LNS_FIXED_ADVANCE_PC: UWord = 9
private DW_LNE_END_SEQUENCE: UWord = 1
private DW_LNE_SET_ADDRESS: UWord = 2
