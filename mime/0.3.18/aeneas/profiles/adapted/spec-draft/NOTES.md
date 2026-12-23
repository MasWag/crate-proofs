# Release-behaviour discrepancies noticed while specifying

> Historical note (2026-12-15): these candidates are superseded by the records in
> `verification/findings/` (MIME-001 to MIME-008); see that README for upstream status.

The specification agent wrote these notes on 2026-12-14 from the locked release source in
`.work/source` (mime 0.3.18) and a native probe. They are candidate findings. None has a
record under `verification/findings/`, and none has been reported upstream. "Confirmed"
means the release produced the stated output natively. Each F-number is also a
closed test vector in `SpecModel.lean`, run against both `relParse` and `specParse`.

## Native probe

The probe was a throwaway Cargo project in the session scratchpad
(`.../scratchpad/mime-spec`). It depended on the untouched release by path, had no other
dependencies, and ran with `cargo +1.94.1 run --offline` on `aarch64-apple-darwin`:

- `src/main.rs` contains the spot probes quoted below. It ran in the debug profile.
- `src/bin/diff.rs` is an exhaustive enumeration in the release profile. It covers
  111,111 parse inputs over `a A / ; = " SP + \ HTAB` up to 5 symbols, and 597,871
  `MimeIter` inputs over `a / ; = " SP , é @` up to 6 symbols. For each parse input it
  prints the type, subtype, suffix, essence, `as_ref`, the parameter names and values, or
  the exact error. For each `MimeIter` input it prints the item sequence.

A Lean `--run` of the model, using a copy of `SpecModel.lean` with a `main` and without
`native_decide`, produced the same format. The comparison found the following:

- `relParse` matches the release on all 111,111 parse inputs.
- `iterAll relIterNext` matches on all 66,430 iterator inputs up to 5 symbols.
- No counterexample was found to `spec_rel_agree_on_common`, to the round trip of either
  parser, to the fuel bound, or to `MimeIterSafetyContract` for `relIterNext`.

The value flag (`insensitive`) was not part of the differential. It was checked only by
spot probes. The probe is not kept in the repository. The primary should move anything
worth keeping into the version's native evidence.

## Parser acceptance and errors (A1)

### F1. Empty subtype accepted

- Input: `"text/"` and `"a/"`.
- Intended: rejected. RFC 7231 §3.1.1.1 defines `subtype = token`, and RFC 7230 §3.2.6
  defines `token = 1*tchar`.
- Release: `Ok`, with subtype `""`, `as_ref` `"text/"` and essence `"text/"`.
  `MimeIter::new("text/, a/b")` yields `Ok("text/")`. Confirmed.
- Cause: the subtype loop returns `Ok` at end of input without checking `i > start`
  (`parse.rs:143`). `"text/;"` is rejected, because that `;` needs `i > start`.

### F2. Empty unquoted parameter value accepted at the end only

- Input: `"a/b;p="`.
- Intended: rejected, because `parameter = token "=" ( token / quoted-string )`.
- Release: `Ok`, with parameter `p = ""`. `"a/b;p=;q=x"` gives `InvalidToken{6,';'}`, so
  an empty value is accepted at the end of input but rejected before `;`. Confirmed.
- Cause: the `None` arm of the unquoted value loop (`parse.rs:247`) does not check
  `i > start`, while the `;` arm does.

### F3. Empty quoted string rejected; `"""` accepted as a one-quote value

- Input: `a/b;p=""` and `a/b;p="""`.
- Intended: the first is accepted with `p = ""` (RFC 7230 §3.2.6, `*( qdtext / quoted-pair )`
  may be empty). The second is rejected, because `"` is not `qdtext`.
- Release: the first gives `MissingQuote`, and `a/b;p="";q=x` also gives `MissingQuote`.
  The second gives `Ok` with value `"`. Confirmed.
- Cause: the closing quote needs `i > start` (`parse.rs:222`). At `i == start` the quote
  falls through to `is_restricted_quoted_char`, which accepts `"`.

### F4. OWS before `;` rejected after a token, accepted after a quoted value

- Input: `"a/b ;p=x"`, `"a/b;p=x ;q=y"` and `"a/b;p=\"x\" ;q=y"`.
- Intended: all three accepted. RFC 7231 §3.1.1.1 gives `*( OWS ";" OWS parameter )`.
- Release: `InvalidToken{3,' '}` for the first, `InvalidToken{7,' '}` for the second, and
  `Ok` for the third. Confirmed.
- Cause: only the loop after a closing quote skips SP (`parse.rs:271`).

### F5. HTAB is never OWS

- Input: `"a/b;\tp=x"` and `"a/b\t;p=x"`.
- Intended: accepted (RFC 7230 §3.2.3: `OWS = *( SP / HTAB )`).
- Release: `InvalidToken{4,9}` and `InvalidToken{3,9}`. Confirmed.

### F6. HTAB inside a quoted string rejected

- Input: `"a/b;p=\"a\tb\""`.
- Intended: accepted, because `qdtext` includes HTAB.
- Release: `InvalidToken{8,9}`. Confirmed. `is_restricted_quoted_char` requires
  `c > 31` (default D2).

### F7. `quoted-pair` not recognised

- Input: `a/b;p="a\"b"`.
- Intended: accepted, with the raw value `a\"b` (RFC 7230 §3.2.6).
- Release: the value ends at the escaped quote, and then `b` gives `InvalidToken{10,'b'}`.
  Confirmed. `a/b;p="a\\b"` is accepted with the raw value `a\\b`. The specification
  also keeps quoted-pairs verbatim in values, so values are not unescaped. Equality
  therefore distinguishes `p="\x"` from `p=x`; that is noted as a limitation, not a
  finding.

### F11. Trailing SP after a closing quote accepted (minor)

- Input: `"a/b;p=\"x\" "`.
- Intended: rejected. Trailing OWS without `;` is not in the grammar, and RFC 7230 §3.2.4
  field values carry no trailing whitespace.
- Release: `Ok`, and `as_ref` keeps the trailing space. `"a/b;p=x "` is rejected with
  `InvalidToken{7,' '}`. Confirmed. This is low severity; it is recorded because it
  makes acceptance depend on the value's quoting.

## Equality (A3)

### F8. `Mime == &str` disagrees with parse-then-compare for parameterless types

- Input: `mime::TEXT_PLAIN == "text/plain;"`, and `m == "text/plain;"` where
  `m = "text/plain;".parse::<Mime>().unwrap()`.
- Intended: both true. The string parses, and the parsed value equals `TEXT_PLAIN`.
  `tests/regressions.rs` asserts, for each equivalent spelling `b`, both `left == right`
  and `left == b`, and the comment in `mime_eq_str` ("quoted values use the same rules as
  Mime") states the same intent.
- Release: both false, and both directions agree. `"text/plain;".parse() == TEXT_PLAIN` is
  true. The same holds for `"text/plain; "`. Confirmed.
- Cause: when the value has no parameters, `mime_eq_str` returns
  `eq_ascii(source, s)` without parsing (`lib.rs:269–271`). A parsed value without
  parameters drops the trailing `;`/SP from its source.
- Consequence: a value is not equal to the very string it was parsed from.

### F12. `Name` equality observes the `insensitive` flag (documentation)

- Input: `"a/b; foo=utf-8; charset=UTF-8"`. Here `get_param("foo")` returns `"utf-8"` with
  `insensitive = false`.
- Observed: `foo == mime::UTF_8` is false, `foo == "UTF-8"` is false, and
  `foo == "utf-8"` is true. `foo.cmp(&charset_value)` is `Less`, although both have the
  bytes `utf-8`. Confirmed.
- Assessment: this is consistent with the crate's design: only `charset` values are
  case-insensitive (`test_case_sensitive_values`). The `Name` rustdoc says "In most cases,
  `Name`s are compared ignoring case", without saying that derived `==` and `cmp` also
  compare the flag. It is a documentation finding, not a contract refutation. A3-N2
  states the structural behaviour.

## `MimeIter` (A4)

### F9. An invalid byte inside an element acts as a separator

- Input and release output, all confirmed:
  - `"text/pl@in, text/html"` gives `Ok("text/pl")`, `Err("in")`, `Ok("text/html")`.
  - `"text/html ;level=1, a/b"` gives `Ok("text/html")`, `Err("level")`, `Err("1")`,
    `Ok("a/b")`. The parameter is lost, and a type without it is reported as `Ok`.
  - `"a/b c/d"` gives `Ok("a/b")`, `Ok("c/d")`.
  - `"a/b;c=d=e"` gives `Ok("a/b;c=d")`.
- Intended: one item per comma-separated element (RFC 7230 §7; RFC 7231 §5.3.2 `Accept`
  is a `#( media-range … )` list). That gives `Err("text/pl@in")`, `Ok("text/html")` for
  the first input, and `Ok(text/html;level=1)`, `Ok("a/b")` for the second.
- Release cause: on `InvalidToken` at a position `p > 0`, the iterator reparses only the
  prefix before the invalid byte (`parse.rs:73–93`).
- Assessment: this is design-level. The release's own test
  `iterator_skips_whole_unicode_characters` asserts that `"é😀text/plain😀application/json"`
  yields `text/plain` and `application/json`, and the crate tests treat non-ASCII
  characters as separators. The reportable part is that a truncated prefix is returned
  as `Ok`, which silently changes the media type (`text/pl`) or drops parameters
  (`level=1`). F4 and F5 widen it: RFC-valid OWS before `;` triggers the truncation.

### F10. A malformed last element is silently dropped

- Input: `"text/html, invalid"` yields only `Ok("text/html")`, while `"invalid, text/html"`
  yields `Err("invalid")`, `Ok("text/html")`. `"a/b, c/d;p"` yields only `Ok("a/b")`.
  `"a/b;p=\"x"` yields nothing. All confirmed.
- Intended: an element that does not parse yields `Err(element)` wherever it appears.
  This is the pattern of `test_parse_iterator_invalid`.
- Release cause: a `MissingSlash`, `MissingEqual` or `MissingQuote` on the remaining input
  returns `None` (`parse.rs:95–98`). A middle element is reported only because the next
  `,` makes it an `InvalidToken`.

## Observations, not deviations from the stated contracts

- `as_ref()`/`Display` keeps a trailing `;` or SP when there are parameters
  (`"text/plain; charset=utf-8; "` keeps it) and drops it when there are none
  (`"text/plain; "` becomes `"text/plain"`). The output is not always an RFC
  `media-type`. Confirmed. A1 specifies this crate behaviour.
- Duplicate parameters are kept, and `get_param` returns the first match:
  `"a/b; p=1; P=2"` gives `Some("1")`. Confirmed. RFC 6838 §4.3 is recalled as saying
  that specifying a parameter more than once is an error; the reviewer should check the
  exact wording. Neither RFC 7231 nor the crate documents a rule.
- An empty suffix is possible: `"a/b+"` gives `suffix() == Some("")`. Confirmed.
- A `+` as the first subtype byte is not a suffix delimiter: `"a/+xml"` gives subtype
  `+xml` and suffix `None`. Confirmed.
- Eq, Ord and Hash are consistent: all three use the essence and the parameter sequence,
  and atoms are used only for constant-to-constant `==`. The 32 constants are pairwise
  unequal under `mimeEq`, which a test vector checks.
- The task brief counted 39 `Name` constants. The release `names!` block defines 38.
- No panic was found. `MimeIter` slicing stays on character boundaries, because an
  `InvalidToken` byte is always ASCII or follows an ASCII byte. That argument comes from
  source inspection, is also stated as A4-S, and was checked in the model enumeration.
