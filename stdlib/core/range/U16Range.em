package emerge.core.range

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through U16.rangeToInclusive, `a..<b` through U16.rangeToExclusive
export class U16Range : Interval<U16> & Iterable<U16> & SizedRange<U16> & BidirectionalRange<U16> & RandomAccessRange<U16> & Copyable {
    private var _start: U16 = init
    private var _endInclusive: U16 = init

    export override nothrow get fn start(self) -> U16 = self._start
    export override nothrow get fn endInclusive(self) -> U16 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return (self._endInclusive - self._start).toUWord() + 1
    }

    export override get fn front(self) -> U16 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> U16 {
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
            // popping the last element; incrementing start would overflow if it is U16.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is U16.min()
            set self._start = 1
            set self._endInclusive = 0
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> U16 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start + index.asU32().asU16()
    }

    export override fn copy(self) -> own U16Range = U16Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own U16Range = self.copy()

    export override operator fn contains(self, value: U16) -> Bool = value >= self._start and value <= self._endInclusive
}
