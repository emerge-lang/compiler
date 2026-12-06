package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U8.rangeToInclusive, `a..<b` through U8.rangeToExclusive
export class U8Range : Iterable<U8> & SizedRange<U8> & BidirectionalRange<U8> & RandomAccessRange<U8> & Copyable {
    export var start: U8 = init
    export var endInclusive: U8 = init

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return (self.endInclusive - self.start).toUWord() + 1
    }

    export override get fn front(self) -> U8 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.start
    }

    export override get fn back(self) -> U8 {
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
            // popping the last element; incrementing start would overflow if it is U8.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is U8.min()
            set self.start = 1
            set self.endInclusive = 0
            return
        }

        set self.endInclusive = self.endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U8 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self.start + index.asU32().asU8()
    }

    export override fn copy(self) -> own U8Range = U8Range(self.start, self.endInclusive)
    export override fn asRange(self) -> own U8Range = self.copy()

    export operator fn contains(self, value: U8) -> Bool = value >= self.start and value <= self.endInclusive
}
