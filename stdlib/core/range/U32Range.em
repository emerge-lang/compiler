package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U32.rangeToInclusive, `a..<b` through U32.rangeToExclusive
export class U32Range : Iterable<U32> & SizedRange<U32> & BidirectionalRange<U32> & RandomAccessRange<U32> & Copyable {
    export var start: U32 = init
    export var endInclusive: U32 = init

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return (self.endInclusive - self.start).toUWord() + 1
    }

    export override get fn front(self) -> U32 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.start
    }

    export override get fn back(self) -> U32 {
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
            // popping the last element; incrementing start would overflow if it is U32.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is U32.min()
            set self.start = 1
            set self.endInclusive = 0
            return
        }

        set self.endInclusive = self.endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U32 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self.start + index.asU32()
    }

    export override fn copy(self) -> own U32Range = U32Range(self.start, self.endInclusive)
    export override fn asRange(self) -> own U32Range = self.copy()

    export operator fn contains(self, value: U32) -> Bool = value >= self.start and value <= self.endInclusive
}
