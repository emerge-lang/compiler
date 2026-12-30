package emerge.core.range

import emerge.core.safemath.{minusModulo, plusModulo}

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through S64.rangeToInclusive, `a..<b` through S64.rangeToExclusive
export class S64Range : Interval<S64> & Iterable<S64> & SizedRange<S64> & BidirectionalRange<S64> & RandomAccessRange<S64> & Copyable {
    private var _start: S64 = init
    private var _endInclusive: S64 = init

    export override nothrow get fn start(self) -> S64 = self._start
    export override nothrow get fn endInclusive(self) -> S64 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        distance = self._endInclusive.minusModulo(self._start).toU64Lossy()
        if distance > UWord.max().toU64() {
            // on a target where UWord is narrower than 64 bits, the size doesn't fit. Overflow just like
            // the + 1 below does for the range of all values.
            return UWord.max() + 1
        }

        return distance.asUWord() + 1
    }

    export override get fn front(self) -> S64 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> S64 {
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
            // popping the last element; incrementing start would overflow if it is S64.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is S64.min()
            set self._start = 0
            set self._endInclusive = -1
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> S64 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start.plusModulo(index.toS64Lossy())
    }

    export override fn copy(self) -> own S64Range = S64Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own S64Range = self.copy()

    export override operator fn contains(self, value: S64) -> Bool = value >= self._start and value <= self._endInclusive
}
