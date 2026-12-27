package emerge.std.collections

import emerge.platform.panic
import emerge.core.ArrayIndexOutOfBoundsError
import emerge.core.range.Iterable
import emerge.core.range.SizedRange
import emerge.core.range.RandomAccessRange
import emerge.core.range.EmptyRangeException
import emerge.core.range.BidirectionalRange

export class ArrayList<X : Any> : List<X> {
    private var storage: Array<X?> = Array.new::<X?>(20, null)
    private var _size: UWord = 0

    // @return an empty list that can take [capacity] elements before it has to allocate again
    export fn withCapacity<T : Any>(capacity: UWord) -> own ArrayList<T> {
        list: own _ = ArrayList::<T>()
        // enlarge() doubles the capacity, so it must not be 0
        set list.storage = Array.new::<T?>(capacity.coerceAtLeast(1), null)
        return list
    }

    export override nothrow get fn size(self) -> UWord = self._size

    export override fn append(self: mut _, element: X) {
        if self._size >= self.storage.size {
            self.enlarge()
        }
        set self.storage[self._size] = element
        set self._size = self._size + 1
    }

    export override fn prepend(self: mut _, element: X) {
        self.insertBeforeIndex(0, element)
    }

    export override fn insertBeforeIndex(self: mut _, index: UWord, element: X) {
        if self._size >= self.storage.size {
            self.enlarge()
        }
        Array.copy(self.storage, index, self.storage, index + 1, self._size - index)
        set self.storage[index] = element
        set self._size = self._size + 1
    }

    export override operator fn getAtIndex<^m>(self: ^m _, index: UWord) -> ^m X {
        if index >= self._size {
            throw ArrayIndexOutOfBoundsError(index)
        }

        return self.storage[index]!!
    }

    export override operator fn setAtIndex(self: mut _, index: UWord, element: X) {
        if index >= self._size {
            throw ArrayIndexOutOfBoundsError(index)
        }

        set self.storage[index] = element
    }

    export override fn removeAtIndex(self: mut _, index: UWord) -> X {
        if index >= self._size {
            throw ArrayIndexOutOfBoundsError(index)
        }

        value = self.storage[index]!!

        Array.copy(self.storage, index + 1, self.storage, index, self._size - index - 1)
        set self._size = self._size - 1
        set self.storage[self._size] = null

        return value
    }
    
    export nothrow fn getOrPanic<^m>(self: ^m _, index: UWord) -> ^m X {
        if index >= self._size  {
            panic("arraylist index out of bounds!")
        }
        
        return self.storage.getOrPanic(index) ?: panic("null value shouldn't be present!")
    }

    export override fn asRange<^m>(capture self: ^m _) -> own SizedRange<^m X> & RandomAccessRange<^m X> & BidirectionalRange<^m X> = ArrayListRange(self)

    // the array holds the same elements as this list, so it is only own if they are const; see copyToArrayOfConst
    export fn copyToArray<^m>(self: ^m _) -> mut Array<^m X> {
        if self._size == 0 {
            return Array.empty::<^m X>()
        }

        array: mut _ = Array.new::<^m X>(self._size, self.storage[0]!!)
        foreach i in 1..<self._size {
            array.setOrPanic(i, self.storage.getOrPanic(i)!!)
        }
        return array
    }

    private fn enlarge(self: mut _) {
        newStorage: mut _ = Array.new::<X?>(self.storage.size * 2, null)
        Array.copy(self.storage, 0, newStorage, 0, self.storage.size)
        set self.storage = newStorage
    }
}

// like ArrayList.copyToArray; with elements that are const, the copy is an own array
export fn copyToArrayOfConst<X : const Any>(self: read ArrayList<X>) -> own Array<X> {
    if self.size == 0 {
        return Array.empty::<X>()
    }

    array: own _ = Array.new::<X>(self.size, self[0])
    foreach i in 1..<self.size {
        array.setOrPanic(i, self[i])
    }
    return array
}

// the elements of a list, as they are read through a reference of mutability ^m to it
private class ArrayListRange<^m, T : Any> : SizedRange<^m T> & RandomAccessRange<^m T> & BidirectionalRange<^m T> {
    ref list: ^m ArrayList<T> = init
    var frontIndex: UWord = 0
    var backIndexPlus1: UWord = self.list.size

    override get fn size(self) = self.backIndexPlus1 - self.frontIndex

    private get fn isEmpty(self) = self.frontIndex >= self.backIndexPlus1 or self.frontIndex >= self.list.size

    override get fn front(self) -> ^m T {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.list.storage[self.frontIndex]!!
    }

    override get fn back(self) -> ^m T {
        if self.isEmpty {
            throw EmptyRangeException()
        }

        return self.list.storage[self.backIndexPlus1 - 1]!!
    }

    override fn popFront(self: mut _) {
        if self.isEmpty {
            return
        }

        set self.frontIndex = self.frontIndex + 1
    }

    override fn popBack(self: mut _) {
        if self.isEmpty {
            return
        }

        set self.backIndexPlus1 = self.backIndexPlus1 - 1
    }

    override fn getAtIndex(self, index: UWord) -> ^m T {
        actualIndex = self.frontIndex + index
        if actualIndex >= self.backIndexPlus1 or actualIndex >= self.list.size {
            throw EmptyRangeException()
        }

        return self.list.getOrPanic(actualIndex)
    }
}