package emerge.core.range

import emerge.core.safemath.{minusModulo, plusModulo}

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through S8.rangeToInclusive, `a..<b` through S8.rangeToExclusive
export class S8Range : Interval<S8> & Iterable<S8> & SizedRange<S8> & BidirectionalRange<S8> & RandomAccessRange<S8> & Copyable {
    private var _start: S8 = init
    private var _endInclusive: S8 = init

    export override nothrow get fn start(self) -> S8 = self._start
    export override nothrow get fn endInclusive(self) -> S8 = self._endInclusive

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return self._endInclusive.minusModulo(self._start).asU8().toUWord() + 1
    }

    export override get fn front(self) -> S8 {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self._start
    }

    export override get fn back(self) -> S8 {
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
            // popping the last element; incrementing start would overflow if it is S8.max()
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
            // popping the last element; decrementing endInclusive would overflow if it is S8.min()
            set self._start = 0
            set self._endInclusive = -1
            return
        }

        set self._endInclusive = self._endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> S8 {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self._start.plusModulo(index.asU32().asU8().asS8())
    }

    export override fn copy(self) -> own S8Range = S8Range(self._start, self._endInclusive)
    export override fn asRange(self) -> own S8Range = self.copy()

    export override operator fn contains(self, value: S8) -> Bool = value >= self._start and value <= self._endInclusive
}
