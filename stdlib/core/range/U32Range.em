package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U32.rangeToInclusive, `a..<b` through U32.rangeToExclusive
export class U32Range : Interval<U32> & Iterable<U32> & SizedRange<U32> & BidirectionalRange<U32> & RandomAccessRange<U32> & Copyable {
    private var _start: U32 = init
    private var _endInclusive: U32 = init

    export override nothrow get fn start(self) -> U32 = self._start
    export override nothrow get fn endInclusive(self) -> U32 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return (self._endInclusive - self._start).toUWord() + 1
    }

    export override get fn front(self) -> U32 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> U32 {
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
            // popping the last element; incrementing start would overflow if it is U32.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is U32.min()
            set self._start = 1
            set self._endInclusive = 0
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U32 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start + index.toU32Lossy()
    }

    export override fn copy(self) -> own U32Range = U32Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own U32Range = self.copy()

    export override operator fn contains(self, value: U32) -> Bool = value >= self._start and value <= self._endInclusive
}
