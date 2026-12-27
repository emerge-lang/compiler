package emerge.std

import emerge.core.range.{InputRange, SizedRange, EmptyRangeException}
import emerge.std.collections.{List, ArrayList}

// Takes all elements out of [self], which is empty afterwards. For elements that aren't const, see [collectToMutList].
// @return the elements in the order of the range; NonToken, so that the list can become const
export fn collectToList<T : const Any>(borrow self: mut InputRange<T>) -> own List<T> & NonToken {
    list: own _ = ArrayList.withCapacity::<T>(sizeIfKnown(self))
    while true {
        element = try {
            self.front
        } catch e {
            if e is EmptyRangeException {
                break
            }
            throw e
        }
        list.append(element)
        self.popFront()
    }
    return list
}

// Like [collectToList], for elements of any mutability. Others may refer to these elements, too, so the list isn't own.
export fn collectToMutList<T : Any>(borrow self: mut InputRange<T>) -> mut List<T> {
    list: mut _ = ArrayList.withCapacity::<T>(sizeIfKnown(self))
    while true {
        element = try {
            self.front
        } catch e {
            if e is EmptyRangeException {
                break
            }
            throw e
        }
        list.append(element)
        self.popFront()
    }
    return list
}

// @return the number of elements in [range] if it is a [SizedRange], 0 otherwise
private fn sizeIfKnown(borrow range: read InputRange<*>) -> UWord = if (range is SizedRange<*>) range.size else 0
