# Creusot contracts for mime 0.3.18 release bodies

Subject: the release bodies in `src/` (a copy of the locked release with the adaptations in
[correspondence.md](correspondence.md)). Contracts are representation-level counterparts of A2, and D5, of the
[adapted-profile specification](../aeneas/profiles/adapted/specification.md) for the
release representation: the text of a `Mime` is `source_chars(source)` (a `Seq<char>`),
byte offsets relate to it through UTF-8 (`Seq<char>::to_bytes`), and
`byte_slice(s, a, b, out)` means `out` is the run of characters between byte offsets `a`
and `b` (see [str_model.rs](src/str_model.rs)).

Representation premise. The release has no type invariant; every accessor body slices the
text at stored offsets and panics when an offset is not a character boundary. Each
contract therefore states that premise explicitly (`boundary(...)`, ordered offsets and no
overflow of `+ 1`); this matches the release panic conditions in debug builds (release
builds wrap the addition). For values produced by the parser all offsets are positions of
ASCII delimiters; the analogous index-bounds invariant is proved only for the Aeneas
byte-level copy (`parse_valid`), and the character-boundary premise for release values is
not proved.

| Function | Precondition | Postcondition |
| --- | --- | --- |
| `Source::as_ref` (private) | none | returns the stored text |
| `Mime::semicolon` (private) | none | returns the recorded `;` offset |
| `Mime::type_` | `slash` is a boundary | `byte_slice(text, 0, slash)`, case-insensitive name |
| `Mime::subtype` | `slash+1 ≤ end`, both boundaries, `slash+1` fits in `usize` | `byte_slice(text, slash+1, end)` with `end` = `+` offset, else `;` offset, else text length |
| `Mime::suffix` | if a `+` is recorded at `p`: `p+1 ≤ e`, both boundaries | `None` without `+`; else `byte_slice(text, p+1, e)` with `e` = `;` offset or text length |
| `Mime::essence_str` | `e` is a boundary | `byte_slice(text, 0, e)` |
| `AsRef<str> for Mime` | none | returns the text |
| `From<Name> for &str` | none | returns the name's text |
| `Name::as_str` | none | returns the name's text |
| `MimeIter::new` | none | position 0 over the given string |

Not specified here (see results.md): parsing, `MimeIter::next`, comparisons, `get_param`,
`Params::next`/`size_hint`, `Clone`, constants, `Debug`/`Display`/`Hash`.
