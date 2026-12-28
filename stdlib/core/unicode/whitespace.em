package emerge.core.unicode

// @return whether [codepoint] has the unicode property White_Space. Among others, that is the space, tabs, line breaks
// and the no-break space U+00A0, but not the zero width space U+200B.
export nothrow fn isWhitespace(codepoint: U32) -> Bool {
    if codepoint <= 0x20 {
        // tab, line feed, vertical tab, form feed, carriage return
        return codepoint == 0x20 or (codepoint >= 0x09 and codepoint <= 0x0D)
    }
    if codepoint < 0x1680 {
        return codepoint == 0x85 or codepoint == 0xA0
    }

    return codepoint == 0x1680
        or (codepoint >= 0x2000 and codepoint <= 0x200A)
        or codepoint == 0x2028
        or codepoint == 0x2029
        or codepoint == 0x202F
        or codepoint == 0x205F
        or codepoint == 0x3000
}
