package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U64.rangeToInclusive, `a..<b` through U64.rangeToExclusive
export class U64Range : Iterable<U64> & SizedRange<U64> & BidirectionalRange<U64> & RandomAccessRange<U64> & Copyable {
    export var start: U64 = init
    export var endInclusive: U64 = init

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        distance = self.endInclusive - self.start
        if distance > UWord.max().asU64() {
            // on a target where UWord is narrower than 64 bits, the size doesn't fit. Overflow just like
            // the + 1 below does for the range of all values.
            return UWord.max() + 1
        }

        return distance.asUWord() + 1
    }

    export override get fn front(self) -> U64 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.start
    }

    export override get fn back(self) -> U64 {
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
            // popping the last element; incrementing start would overflow if it is U64.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is U64.min()
            set self.start = 1
            set self.endInclusive = 0
            return
        }

        set self.endInclusive = self.endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U64 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self.start + index.asU64()
    }

    export override fn copy(self) -> own U64Range = U64Range(self.start, self.endInclusive)
    export override fn asRange(self) -> own U64Range = self.copy()

    export operator fn contains(self, value: U64) -> Bool = value >= self.start and value <= self.endInclusive
}
