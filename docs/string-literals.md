# String literals

A string literal is text between double quotes: `"Hello, World!"`. Everything up to the next unescaped `"` belongs
to it, line breaks included: a literal can span several lines, and its line breaks are part of the string.

A backslash starts an escape sequence:

| escape      | stands for                                         |
|-------------|----------------------------------------------------|
| `\n`        | line feed, U+000A                                  |
| `\r`        | carriage return, U+000D                            |
| `\t`        | horizontal tab, U+0009                             |
| `\0`        | null character, U+0000                             |
| `\"`        | `"`                                                |
| `\\`        | `\`                                                |
| `\u{…}`     | the unicode code point with the hexadecimal number between the braces, e.g. `\u{E4}` for `ä`, `\u{1F600}` for `😀` |
| `\{…}`      | starts [string interpolation](#string-interpolation); the expression goes between the braces |

Every other character after a backslash is an error. That keeps all of them free for later additions: no existing
code can change its meaning when one is added.

## Unicode and UTF-8

A `String` holds UTF-8, and the compiler only ever puts valid UTF-8 into a binary:

* Source files are UTF-8; a leading byte order mark is skipped. Bytes that are not valid UTF-8 are an error
  (`MalformedSourceEncodingDiagnostic`), so text written directly into a literal is valid.
* `\u{…}` takes one to six hexadecimal digits (`0-9`, `a-f`, `A-F`) and only accepts unicode scalar values: code
  points up to `10FFFF`, except the surrogates `D800` to `DFFF`. Surrogates only exist to encode other code points in
  UTF-16, and cannot be encoded in UTF-8.
* Should a literal ever contain something that is not valid UTF-16 nonetheless, encoding it fails with an internal
  compiler error instead of putting a replacement character into the binary.

`\0` is safe to use: a `String` stores the number of its bytes instead of relying on a terminating null.

## Codepoints

There are no character literals. A codepoint is a `U32`, and is written as a string literal with an index:

```
foreach codepoint in line {
    if codepoint == "#"[0] {
        ...
    }
}
```

The compiler replaces a string literal that is indexed with an integer literal by the codepoint. So this creates no
`String` at runtime, can be used in `nothrow` functions, and an index that is out of bounds is an error at compile time.
The type is `U32` everywhere, as for every other `string[index]`.

## String interpolation

An expression in `\{` and `}` is evaluated, and its result is inserted into the string:

```
greeting = "Hello \{name}, you have \{inbox.size} new messages"
```

Interpolated expressions are evaluated from left to right, exactly once. If an expression or its printing throws, the
later parts of the template are not evaluated. To write a backslash followed by `{`, escape the backslash: `"\\{"`.

The value of an interpolated expression must be non-null and have an applicable `printTo` function. Types implementing
`Printable` provide this function through the interface; `String` also supports interpolation. There is no implicit
`toString()` or null conversion.

A template writes its literal chunks and interpolated values into one memory-buffered `PrintStream`, then creates a
fresh `own String` from the buffered bytes. Values are appended directly with `printTo`, without creating an
intermediate string for each value. Templates are potentially throwing and are not compile-time constants; plain
string literals keep their existing constant and `nothrow` behavior.

There is no formatting syntax inside the braces. Use a function call in the expression for padding, number bases, and
other formatting.

For the lexer, the expression in the braces is a sequence of ordinary tokens, followed by the rest of the literal.
It finds the closing `}` by counting braces, as the expression can contain braces itself
(`"\{if x { a; } else { b; }}"`), and has to handle string literals nested in it (`"\{greet("world")}"`).

### Decided against

* **`{expr}`, without a backslash** (Python f-strings, C#). It is the simplest form, but turns every brace in every
  literal into code. JSON, templates and regular expressions would need every `{` escaped.
* **`$name` and `${expr}`** (Kotlin, Groovy). `$` already means the length in index expressions (`a[$ - 1]`), and
  `$` is common in strings: mangled names like `"$EM…"` in `emerge.platform` and in the tests, and keys in JSON
  Schema (`$ref`) or MongoDB queries (`$set`). `"$user.name"` inserting `user` followed by the text `.name` is a
  well-known trap in Kotlin.
* **`\(expr)`** (Swift). Has the same advantages as `\{expr}`, but `\{expr}` is in line with `\u{…}` and with
  emerge blocks, and nested calls do not stack up parentheses: `\(foo(x))`.
* **A prefix that enables interpolation**, like `f"…"` or `$"…"`. It makes two kinds of string literal, adding an
  interpolation means changing the prefix, and JSON in an interpolated literal still needs escaping.
* **Template literals in backticks** (JavaScript). Backticks delimit identifiers in emerge.

## Left for later

* Raw string literals, without escape sequences and interpolation, for regular expressions and the like.

## Decided against

* **`ꯍ` with exactly four digits** (Java, Kotlin). Code points beyond `FFFF`, most emoji among them, would need
  two escapes for a surrogate pair. The lexer works on code points, not on UTF-16, and the braces make it clear
  where the escape ends.
* **`\b`, `\f`, `\v` and `\a`.** Rarely needed; `\u{8}` and the like cover them.
* **`\'`.** There are no character literals, so a `'` never needs escaping.

## Where it is implemented

| what                                     | where                                                               | diagnostic                          |
|------------------------------------------|---------------------------------------------------------------------|-------------------------------------|
| decoding source files                    | `SourceSet.load` and `SourceTextDecoder` in `frontend/…/lexer`      | `MalformedSourceEncodingDiagnostic` |
| string literals and escape sequences     | `collectStringContent` and the functions below it in `lexer.kt`     | `IllegalEscapeSequenceDiagnostic`   |
| string templates                         | `StringTemplateExpression`, `BoundStringTemplateExpression`         | `StringInterpolationNotPrintableDiagnostic` |
| `"#"[0]` as a constant                   | `AstIndexAccessExpression`, `BoundStringLiteralCodepointExpression` | `StringLiteralIndexOutOfBoundsDiagnostic` |
| encoding to UTF-8                        | `BoundStringLiteralExpression.toBackendIrExpression`                |                                     |
| `String` constants in the binary         | `emergeStringLiteral` in `llvm-backend/…/codegen/llvm_dsl.kt`       |                                     |

Tests: `LexerTest` (escape sequences, interpolation, illegal sequences and where they are reported),
`StringTemplateParserTest`, `StringLiteralIndexTests`, `StringTemplateTests` and `LiteralErrors` in
`frontend/src/test/kotlin/compiler/negative`, and the `strings` and `stringtemplates` programs in the integration
tests, which check escape sequences and interpolation at runtime.
