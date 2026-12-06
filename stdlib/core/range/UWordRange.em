package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through UWord.rangeToInclusive, `a..<b` through UWord.rangeToExclusive
export class UWordRange : Iterable<UWord> & SizedRange<UWord> & BidirectionalRange<UWord> & RandomAccessRange<UWord> & Copyable {
    export var start: UWord = init
    export var endInclusive: UWord = init

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return self.endInclusive - self.start + 1
    }

    export override get fn front(self) -> UWord {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.start
    }

    export override get fn back(self) -> UWord {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.endInclusive
    }

    private get nothrow fn isEmpty(self) = self.start > self.endInclusive

    export override fn popFront(self: mut _) {
        if self.isEmpty {
            return
        }

        if self.start == self.endInclusive {
            // popping the last element; incrementing start would overflow if it is UWord.max()
            set self.start = 1
            set self.endInclusive = 0
            return
        }

        set self.start = self.start + 1
    }

    export override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        if self.start == self.endInclusive {
            // popping the last element; decrementing endInclusive would overflow if it is UWord.min()
            set self.start = 1
            set self.endInclusive = 0
            return
        }

        set self.endInclusive = self.endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> UWord {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self.start + index
    }

    export override fn copy(self) -> own UWordRange = UWordRange(self.start, self.endInclusive)
    export override fn asRange(self) -> own UWordRange = self.copy()

    export operator fn contains(self, value: UWord) -> Bool = value >= self.start and value <= self.endInclusive
    export operator fn contains(self, value: U8) -> Bool = self.contains(value.toUWord())
    export operator fn contains(self, value: U16) -> Bool = self.contains(value.toUWord())
    export operator fn contains(self, value: U32) -> Bool = self.contains(value.toUWord())
    export operator fn contains(self, value: U64) -> Bool = value >= self.start.asU64() and value <= self.endInclusive.asU64()
    export operator fn contains(self, value: S8) -> Bool = value >= 0 and self.contains(value.asU8().toUWord())
    export operator fn contains(self, value: S16) -> Bool = value >= 0 and self.contains(value.asU16().toUWord())
    export operator fn contains(self, value: S32) -> Bool = value >= 0 and self.contains(value.asU32().toUWord())
    export operator fn contains(self, value: S64) -> Bool {
        if value < 0 {
            return false
        }

        valU64 = value.asU64()
        if valU64 > UWord.max().asU64() {
            return false
        }

        // valU64 is in UWord range, so safe to convert
        return self.contains(valU64.asUWord())
    }
}
