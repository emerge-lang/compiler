package emerge.std.collections

import emerge.core.range.{SizedRange, Iterable, EmptyRangeException}
import emerge.core.safemath.{plusModulo}

export class LinkedList<Element> : List<Element> {
    private var head: mut Node<Element>? = null
    // the last node of the chain that starts at head
    ref private var tail: mut Node<Element>? = null
    private var _size: UWord = 0
    private var version: UWord = 0

    export override nothrow get fn size(self) -> UWord = self._size

    export override fn append(self: mut _, element: Element) {
        node = Node(element)
        set self._size = self._size + 1
        self.bumpVersion()
        if isNull(self.head) {
            set self.head = node
            set self.tail = node
            return
        }

        set self.tail!!.next = node
        set self.tail = node
    }

    export override fn prepend(self: mut _, element: Element) {
        if isNull(self.head) {
            self.append(element)
            return
        }

        node = Node(element)
        set node.next = self.head
        set self.head = node
        set self._size = self._size + 1
        self.bumpVersion()
    }

    export override fn insertBeforeIndex(self: mut _, index: UWord, element: Element) {
        if isNull(self.head) {
            if index == 0 {
                self.append(element)
                return
            }

            throw LinkedListIndexOutOfBoundsError(index)
        }

        when index {
            0 -> self.prepend(element)
            self._size -> self.append(element)
            else -> {
                var nodeBefore = self.getNodeAtIndexMut(index - 1)
                node = Node(element)
                set node.next = nodeBefore.next
                set nodeBefore.next = node
                if index == 0 {
                    set self.head = node
                }
                if isNull(self.tail) {
                    set self.tail = node
                }
                set self._size = self._size + 1
                self.bumpVersion()
            }
        }
    }

    private fn getNodeAtIndex<^m>(self: ^m _, index: UWord) -> ^m Node<Element> {
        var nodesRemaining = index
        var carryNode = self.head
        while not isNull(carryNode) and nodesRemaining > 0 {
            set carryNode = carryNode.next ?: break
            set nodesRemaining = nodesRemaining - 1
        }

        return carryNode ?: throw LinkedListIndexOutOfBoundsError(index)
    }

    private fn getNodeAtIndexMut(self: mut _, index: UWord) -> mut Node<Element> {
        var nodesRemaining = index
        var carryNode = self.head
        while not isNull(carryNode) and nodesRemaining > 0 {
            set carryNode = carryNode.next ?: break
            set nodesRemaining = nodesRemaining - 1
        }

        return carryNode ?: throw LinkedListIndexOutOfBoundsError(index)
    }

    export override operator fn getAtIndex<^m>(self: ^m _, index: UWord) -> ^m Element {
        return self.getNodeAtIndex(index).value
    }

    export override operator fn setAtIndex(self: mut _, index: UWord, element: Element) {
        var node = self.getNodeAtIndexMut(index)
        set node.value = element
        self.bumpVersion()
    }

    export override operator fn removeAtIndex(self: mut _, index: UWord) -> Element {
        if index == 0 {
            if isNull(self.head) {
                throw LinkedListIndexOutOfBoundsError(index)
            }
            newHead = self.head!!.next
            set self.head!!.next = null
            set self.head = newHead
            set self._size = self._size - 1
            self.bumpVersion()
            return
        }

        nodeBefore = self.getNodeAtIndexMut(index - 1)
        nodeToRemove = nodeBefore.next
            ?: throw LinkedListIndexOutOfBoundsError(index)
        nodeAfter = nodeToRemove.next
        set nodeBefore.next = nodeAfter
        set nodeToRemove.next = null
        set self._size = self._size - 1
        self.bumpVersion()
        return nodeToRemove.value
    }

    export override fn asRange<^m>(capture self: ^m _) -> own SizedRange<^m Element> {
        return LinkedListRange(self)
    }

    private fn bumpVersion(self: mut _) {
        set self.version = self.version.plusModulo(1 as UWord)
    }
}

private class Node<Element> {
    var value: Element = init
    private var next: mut Node<Element>? = null
}

private class LinkedListIndexOutOfBoundsError : Error {
    index: UWord = init

    nothrow constructor {
        mixin ThrowableTrait("Index is out of bounds of this linked list")
    }
}

// the elements of a list, as they are read through a reference of mutability ^m to it
private class LinkedListRange<^m, Element> : SizedRange<^m Element> {
    ref private list: ^m LinkedList<Element> = init
    private version = self.list.version
    ref private var head: ^m Node<Element>? = self.list.head
    private var remainingSize: UWord = self.list.size

    export override get fn front(self) -> ^m Element {
        self.checkNotModified()
        head = self.head ?: throw EmptyRangeException()
        return head.value
    }

    export override fn popFront(self: mut _) {
        if self.remainingSize == 0 {
            return
        }

        set self.head = self.head?.next
        set self.remainingSize = self.remainingSize - 1
    }

    private fn checkNotModified(self) {
        if self.version != self.list.version {
            throw ConcurrentModificationError()
        }
    }

    export override get fn size(self) -> UWord {
        self.checkNotModified()
        return self.remainingSize
    }
}