package emerge.core.range

import emerge.core.safemath.{minusModulo, plusModulo}

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through S32.rangeToInclusive, `a..<b` through S32.rangeToExclusive
export class S32Range : Interval<S32> & Iterable<S32> & SizedRange<S32> & BidirectionalRange<S32> & RandomAccessRange<S32> & Copyable {
    private var _start: S32 = init
    private var _endInclusive: S32 = init

    export override nothrow get fn start(self) -> S32 = self._start
    export override nothrow get fn endInclusive(self) -> S32 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return self._endInclusive.minusModulo(self._start).toU32Lossy().toUWord() + 1
    }

    export override get fn front(self) -> S32 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> S32 {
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
            // popping the last element; incrementing start would overflow if it is S32.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is S32.min()
            set self._start = 0
            set self._endInclusive = -1
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> S32 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start.plusModulo(index.toS32Lossy())
    }

    export override fn copy(self) -> own S32Range = S32Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own S32Range = self.copy()

    export override operator fn contains(self, value: S32) -> Bool = value >= self._start and value <= self._endInclusive
}
