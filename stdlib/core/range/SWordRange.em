package emerge.core.range

import emerge.core.safemath.{minusModulo, plusModulo}

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through SWord.rangeToInclusive, `a..<b` through SWord.rangeToExclusive
export class SWordRange : Interval<SWord> & Iterable<SWord> & SizedRange<SWord> & BidirectionalRange<SWord> & RandomAccessRange<SWord> & Copyable {
    private var _start: SWord = init
    private var _endInclusive: SWord = init

    export override nothrow get fn start(self) -> SWord = self._start
    export override nothrow get fn endInclusive(self) -> SWord = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return self._endInclusive.minusModulo(self._start).toUWordLossy() + 1
    }

    export override get fn front(self) -> SWord {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> SWord {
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
            // popping the last element; incrementing start would overflow if it is SWord.max()
            set self._start = 0
            set self._endInclusive = -1
            return
        }

        set self._start = self._start + 1
    }

    export override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        if self._start == self._endInclusive {
            // popping the last element; decrementing endInclusive would overflow if it is SWord.min()
            set self._start = 0
            set self._endInclusive = -1
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> SWord {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start.plusModulo(index.toSWordLossy())
    }

    export override fn copy(self) -> own SWordRange = SWordRange(self._start, self._endInclusive)
    export override fn asRange(self) -> own SWordRange = self.copy()

    export override operator fn contains(self, value: SWord) -> Bool = value >= self._start and value <= self._endInclusive
}
