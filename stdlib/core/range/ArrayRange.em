package emerge.core.range

import emerge.platform.panic

// the elements of an array, as they are read through a reference of mutability ^m to it
export class ArrayRange<^m, Element> : SizedRange<^m Element> & RandomAccessRange<^m Element> & BidirectionalRange<^m Element> {
    ref array: ^m Array<Element> = init
    var frontIndex: UWord = 0
    var backIndexPlus1: UWord = self.array.size

    export override get fn size(self) -> UWord = self.backIndexPlus1 - self.frontIndex

    export override get fn front(self) -> ^m Element {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.array.getOrPanic(self.frontIndex)
    }

    export override get fn back(self) -> ^m Element {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.array.getOrPanic(self.backIndexPlus1 - 1)
    }

    private get nothrow fn isEmpty(self) = self.frontIndex >= self.backIndexPlus1 or self.frontIndex >= self.array.size

    export override fn popFront(self: mut _) {
        if self.isEmpty {
            return
        }

        set self.frontIndex = self.frontIndex + 1
    }

    export override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        set self.backIndexPlus1 = self.backIndexPlus1 - 1
    }

    export override fn getAtIndex(self, index: UWord) -> ^m Element {
        actualIndex = self.frontIndex + index
        if actualIndex >= self.backIndexPlus1 or actualIndex >= self.array.size {
            throw EmptyRangeException()
        }

        return self.array.getOrPanic(actualIndex)
    }
}