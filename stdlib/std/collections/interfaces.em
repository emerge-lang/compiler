package emerge.std.collections

import emerge.core.range.{SizedRange, InputRange, Iterable}

export interface Map<Key : const Equatable<in Key>, Value> : Iterable<read MapEntry<Key, Value>> {
    export operator fn setAtIndex(self: mut _, index: Key, value: Value) -> Value?
    export operator fn getAtIndex<^m>(self: ^m _, borrow index: Key) -> ^m Value?
    export operator fn remove(self: mut _, borrow key: Key) -> Value?
    export operator fn contains(self, borrow key: Key) -> Bool 
    export override fn asRange(capture self) -> own SizedRange<read MapEntry<Key, Value>>
    export get fn size(self) -> UWord
}

export class MapEntry<Key, Value> {
    export key: Key = init
    export var value: Value = init
}

export interface Set<Element : const Equatable<Element>> : Iterable<Element> {
    export operator fn contains(self, borrow element: Element) -> Bool
    export operator fn add(self: mut _, element: Element) -> Bool
    export operator fn remove(self: mut _, borrow element: Element) -> Bool
    export override fn asRange(capture self) -> own InputRange<Element>
    export get fn size(self) -> UWord
}

export interface List<Element> : Iterable<Element> {
    export get fn size(self) -> UWord

    export override fn asRange<^m>(capture self: ^m _) -> own SizedRange<^m Element>

    export fn append(self: mut _, element: Element)
    export fn prepend(self: mut _, element: Element)
    export fn insertBeforeIndex(self: mut _, index: UWord, element: Element)

    export operator fn getAtIndex<^m>(self: ^m _, index: UWord) -> ^m Element
    export operator fn setAtIndex(self: mut _, index: UWord, element: Element)
    export operator fn removeAtIndex(self: mut _, index: UWord) -> Element
}