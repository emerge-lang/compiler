package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U64.rangeToInclusive, `a..<b` through U64.rangeToExclusive
export class U64Range : Interval<U64> & Iterable<U64> & SizedRange<U64> & BidirectionalRange<U64> & RandomAccessRange<U64> & Copyable {
    private var _start: U64 = init
    private var _endInclusive: U64 = init

    export override nothrow get fn start(self) -> U64 = self._start
    export override nothrow get fn endInclusive(self) -> U64 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        distance = self._endInclusive - self._start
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

        return self._start
    }

    export override get fn back(self) -> U64 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._endInclusive
    }

    private get nothrow fn isEmpty(self) = self._start > self._endInclusive

    export override fn popFront(self: mut _) {
        if self.isEmpty {
            return
        }

        if self._start == self._endInclusive {
            // popping the last element; incrementing start would overflow if it is U64.max()
            set self._start = 1
            set self._endInclusive = 0
            return
        }

        set self._start = self._start + 1
    }

    export override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        if self._start == self._endInclusive {
            // popping the last element; decrementing endInclusive would overflow if it is U64.min()
            set self._start = 1
            set self._endInclusive = 0
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U64 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start + index.asU64()
    }

    export override fn copy(self) -> own U64Range = U64Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own U64Range = self.copy()

    export override operator fn contains(self, value: U64) -> Bool = value >= self._start and value <= self._endInclusive
}
