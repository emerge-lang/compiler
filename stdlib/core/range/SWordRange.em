package emerge.core.range

import emerge.core.safemath.{minusModulo, plusModulo}

// the closed range of the numbers from start up to and including endInclusive. Is empty if start > endInclusive.
// `a..=b` creates one through SWord.rangeToInclusive, `a..<b` through SWord.rangeToExclusive
export class SWordRange : Iterable<SWord> & SizedRange<SWord> & BidirectionalRange<SWord> & RandomAccessRange<SWord> & Copyable {
    export var start: SWord = init
    export var endInclusive: SWord = init

    export override get fn size(self) -> UWord {
        if self.isEmpty {
            return 0
        }

        return self.endInclusive.minusModulo(self.start).asUWord() + 1
    }

    export override get fn front(self) -> SWord {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.start
    }

    export override get fn back(self) -> SWord {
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
            // popping the last element; incrementing start would overflow if it is SWord.max()
            set self.start = 0
            set self.endInclusive = -1
            return
        }

        set self.start = self.start + 1
    }

    export override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        if self.start == self.endInclusive {
            // popping the last element; decrementing endInclusive would overflow if it is SWord.min()
            set self.start = 0
            set self.endInclusive = -1
            return
        }

        set self.endInclusive = self.endInclusive - 1
    }

    export override fn getAtIndex(self, index: UWord) -> SWord {
        if index >= self.size {
            throw EmptyRangeException()
        }

        // index < size, so this stays within start..=endInclusive
        return self.start.plusModulo(index.asSWord())
    }

    export override fn copy(self) -> own SWordRange = SWordRange(self.start, self.endInclusive)
    export override fn asRange(self) -> own SWordRange = self.copy()

    export operator fn contains(self, value: SWord) -> Bool = value >= self.start and value <= self.endInclusive
}
