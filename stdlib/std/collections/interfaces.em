package emerge.std.collections

import emerge.core.range.{SizedRange, Iterable}

export interface Map<Key : const Equatable<in Key>, Value> : Iterable<read MapEntry<Key, Value>> {
    export operator fn setAtIndex(self: mut _, index: Key, value: Value) -> Value?
    export operator fn getAtIndex(self, borrow index: Key) -> Value?
    export operator fn remove(self: mut _, borrow key: Key) -> Value?
    export operator fn contains(self, borrow key: Key) -> Bool 
    export override fn asRange(capture self) -> own SizedRange<read MapEntry<Key, Value>>
    export get fn size(self) -> UWord
}

export class MapEntry<Key, Value> {
    export key: Key = init
    export var value: Value = init
}

export interface Set<Element : const Equatable<Element>> {
    export operator fn contains(self, borrow element: Element) -> Bool
    export operator fn add(self: mut _, element: Element) -> Bool
    export operator fn remove(self: mut _, borrow element: Element) -> Bool
}

export interface List<Element> : Iterable<Element> {
    export nothrow get fn size(self) -> UWord

    export override fn asRange(capture self) -> own SizedRange<Element>

    export fn append(self: mut _, element: Element)
    export fn prepend(self: mut _, element: Element)
    export fn insertBeforeIndex(self: mut _, index: UWord, element: Element)

    export operator fn getAtIndex(self, index: UWord) -> Element
    export operator fn setAtIndex(self: mut _, index: UWord, element: Element)
    export operator fn removeAtIndex(self: mut _, index: UWord) -> Element
}