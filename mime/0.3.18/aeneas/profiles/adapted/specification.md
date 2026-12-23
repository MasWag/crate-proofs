# mime 0.3.18 adapted-profile contracts

The specification agent wrote this document on 2026-12-14, before any adapted source or
proof existed. It covers the public behaviour whose release bodies do not extract
unchanged. It refines the [default specification](../default/specification.md) and does
not weaken it. The executable model is [spec-draft/SpecModel.lean](spec-draft/SpecModel.lean),
which compiles with no imports. Candidate findings are in
[spec-draft/NOTES.md](spec-draft/NOTES.md).

Normative sources are RFC 7231 §3.1.1.1 (media-type), RFC 7230 §3.2.3 (OWS), §3.2.6
(token, quoted-string) and §7 (lists), RFC 6838 §4.2, RFC 2046 §4.1.2 (charset is
case-insensitive) and the WHATWG mimesniff "essence". Crate-documented behaviour comes
from the rustdoc, `README.md`, the unit tests in `src/lib.rs` and `src/parse.rs`, and
`tests/regressions.rs`. Places marked **[source]** rely on reading the release
implementation rather than documentation.

## What a theorem in this profile is about

Every theorem is about an adapted function: a byte-level rewrite of a release body,
produced by a recorded add-only patch. A closed theorem establishes the contract for that
function. It reaches the release API only together with the obligations under "Release
correspondence", which Lean does not check. No public API may be reported as verified on
the strength of an adapted theorem alone.

## Conventions

- **Bytes.** A string is its UTF-8 byte list. `&str` becomes `&[u8]` and `String` becomes
  `Vec<u8>`.
- **Total success.** Each contract requires `∃ out, f input = ok out ∧ P out`. A Rust `Err`
  is an `ok` outcome carrying the exact error. A panic, an out-of-range slice or an
  arithmetic overflow is never acceptable.
- **Representation bound.** The only premise allowed on lengths is the Rust slice
  invariant `len ≤ isize::MAX`, and only where the body computes `i + 1`, `semicolon + 2`
  or the compact-`Utf8` offsets (`parse.rs:291–293`). A theorem that uses it must state it.
- **Observables.** `SpecModel.lean` defines these:
  - `MimeObs`: `type_`, `subtype` and `suffix` are the source bytes of the returned
    `Name`s. All three are always `insensitive = true` **[source]**. `essence` is
    `essence_str()`, `source` is `as_ref()` (the `Display` text), and `params` is the
    complete `params()` sequence.
  - `NameObs`: `as_str()` and the `insensitive` flag.
  - `Param`: the name bytes, the value bytes and the value's flag.

  The adapted value must be related to its observables by an abstraction function that
  the primary defines and proves, built from the release accessors (`fieldObs` gives it
  for constants).
- **Private representation.** Contracts say nothing about `ParamSource::Utf8` versus
  `Custom`, `Indexed` pairs or atom numbers, with two exceptions. The `insensitive` flag is
  private, but `Name == &str` and derived `Name ==`/`cmp` observe it, so it is part of
  `NameObs`. Atom numbers are observable only through `Mime ==` between two constants; A3
  requires that this agree with `mimeEq`.
- **Reachable values.** Contracts on `Mime` values quantify over values that are a
  successful `from_str` result, a constant, or a clone of either. `Name` values are those
  returned by the API or the constants. Fields are private, so nothing else can be
  constructed.

## Choice of intended contract

| Area | Intended contract taken from | Why |
| --- | --- | --- |
| Accepted language (A1) | RFC 7231 §3.1.1.1 with RFC 7230 OWS, token and quoted-string, plus one crate extension: a trailing `OWS ";" OWS` | The parser cites RFC 7231 and implements `tchar` **[source: `parse.rs:332–368`]**. The extension is pinned by `test_mime_from_str_empty_parameter_list` |
| Error values (A1) | Release `ParseError` variants with first-offending-byte semantics | Requested. No RFC defines errors |
| Case normalisation and `as_ref` (A1, A2) | Crate behaviour: type, subtype, names and the `charset` value are lowercased; when there are no parameters, the text is chopped to the essence | Rustdoc examples and tests (`test_mime_from_str`, `test_case_sensitive_values`). RFC 7231 says type, subtype and names are case-insensitive. RFC 2046 says the same of `charset` |
| `Mime ==`, `cmp` (A3) | Crate behaviour: equal essence and equal ordered parameter list; quoting is invisible | `tests/regressions.rs` asserts that order and duplicates matter and that `p="x"` equals `p=x`. No RFC defines equality |
| `Mime == &str` (A3) | Parse, then compare | Regression test `equivalent_parameters_have_consistent_equality_hash_and_order` and the comment in `mime_eq_str` |
| `Name` comparisons (A3) | Crate behaviour: the `insensitive` flag selects ASCII case folding; derived `==` and `cmp` are structural | Rustdoc for `Name` ("in most cases … ignoring case") and `test_name_eq` |
| `MimeIter` items (A4) | RFC 7230 §7 list elements | The type exists to iterate comma lists such as `Accept`. The release's own tests pin a different, lenient behaviour, recorded as the behavioural contract |
| `Params`, `get_param` (A5) | Crate behaviour: all parameters in order, duplicates kept, first match wins | Rustdoc and `test_get_param` |
| Constants (A6) | The documented string | The rustdoc of each constant is its string |

Where the release deviates, the intended contract is kept. The deviation is listed as a
candidate refutation (F-numbers refer to NOTES.md), and a **behavioural** contract that
the release can satisfy is stated next to it, labelled as such.

## A1. Parsing — `Mime::from_str`, `parse::parse`, `params_from_str`

Domain: every byte list `s`, including the empty list. No UTF-8 premise is needed. The
release rejects every non-ASCII byte outside quotes and copies bytes inside quotes, so the
algorithm never inspects UTF-8 structure. `from_str(s)` is `parse(s)` with the error
wrapped in `FromStrError { inner }`. The two are one target, and the wrapper must be
covered by its own theorem.

**A1-I (intended).** The outcome agrees with `specParse s`, as stated by
`ParseIntendedContract`:

- Accept exactly `InMediaType` (`specParse_ok_iff`):
  `token "/" token *( OWS ";" OWS token "=" ( token / quoted-string ) ) [ OWS ";" OWS ]`.
  OWS is SP or HTAB. A quoted-string is `DQUOTE *( qdtext / quoted-pair ) DQUOTE` with
  `obs-text` = `%x80-FF`. It may be empty.
- Error precedence is a left-to-right scan:
  1. `InvalidToken { pos, byte }`: `pos` is the first index at which `s[..=pos]` is no
     longer a prefix of any accepted string, and `byte = s[pos]` (`specParse_invalidToken`).
  2. Otherwise the end of input decides. Inside the type (including empty input), the
     result is `MissingSlash`. Inside a parameter name, it is `MissingEqual`. Inside a
     quoted string, including just after a `\`, it is `MissingQuote`.
  3. Otherwise, the input ended where a token was required (empty subtype, empty value) or
     ended with OWS that no `;` follows. The result is `SpecErr.unnamed`: no release
     variant fits, and **any** `Err` satisfies the contract.
- Observables on success, as `mkObs` defines them:
  - `type_` and `subtype` are the lowercased tokens. When the subtype token has a `+` at
    an index ≥ 1, `subtype` is the part before the last such `+` and `suffix` is
    `Some(part after it)`. That suffix may be empty. Otherwise `suffix` is `None`. This is
    RFC 6838 §4.2.8 as quoted in `parse.rs` **[source]**.
  - `essence = type_ ++ "/" ++ full subtype token`, lowercased.
  - `params` is every parameter in input order, duplicates included. A name is
    lowercased. A value is the token, or the bytes strictly between the quotes with any
    quoted-pairs left as written. A value is lowercased exactly when its lowercased name
    is `charset`, and its flag is set in exactly that case.
  - `source` (`as_ref`) is the essence when `params` is empty. Otherwise it is the whole
    input with the lowercasing above applied, keeping quotes, OWS and any trailing
    `; `. This is crate behaviour **[source: `parse.rs:163–172`, `lower_ascii_with_params`]**.
- Round trip (`ParseRoundTripContract`): if `parse s = Ok m`, then `parse(m.as_ref())`
  succeeds with identical observables.

**Refuted for the release** by F1–F7 and F11 (see the table below). A1-I holds wherever
`specParse` and `relParse` agree. The model conjectures (`spec_rel_agree_on_common`) that
when both accept, the observables are equal.

**A1-B (behavioural; release algorithm).** `parse s` is `relParse s`, a transcription of
`parse.rs:104–313` (`ParseBehaviouralContract`). It agreed with the native release on
111,111 enumerated inputs, comparing every observable and the exact error; see the notes.
Its differences from A1-I are:

| Input | Release (A1-B) | Intended (A1-I) | Note |
| --- | --- | --- | --- |
| `text/` | Ok, subtype `""` | rejected (`unnamed`) | F1 |
| `a/b;p=` | Ok, `p=""` | rejected (`unnamed`) | F2 |
| `a/b;p=""` | `MissingQuote` | Ok, `p=""` | F3 |
| `a/b;p="""` | Ok, value `"` | `InvalidToken{8,'"'}` | F3 |
| `a/b ;p=x`, `a/b;p=x ;q=y` | `InvalidToken` at the SP | Ok | F4 |
| `a/b;\tp=x`, `a/b\t;p=x` | `InvalidToken` at the HTAB | Ok | F5 |
| `a/b;p="a<HTAB>b"` | `InvalidToken{8,9}` | Ok | F6 |
| `a/b;p="a\"b"` | `InvalidToken{10,'b'}` | Ok, value `a\"b` | F7 |
| `a/b;p="x" ` | Ok | rejected (`unnamed`) | F11 |

Both contracts accept `*/*`. The release returns the `STAR_STAR` constant there
(`parse.rs:105`). Its observables equal those of the general path, as a test vector
checks.

The private `parse::ParseError` is reachable only as `FromStrError.inner`. The public API
exposes it only through `Debug`/`Display`, which are excluded, and through `MimeIter`,
which splits at `InvalidToken.pos`. An error-value theorem is therefore load-bearing for
A4.

## A2. Accessors on parsed values and constants

For every reachable `m` with observables `o`:

- `type_()` is `Name { o.type_, true }`, `subtype()` is `Name { o.subtype, true }`, and
  `suffix()` is `o.suffix` mapped the same way.
- `essence_str()` is `o.essence`, and `as_ref()` is `o.source`.

All are total. The slices `[..slash]`, `[slash+1..end]` and `[idx+1..end]` are in bounds
under the representation invariant that the parser and the constants establish
(`slash < plus < semicolon ≤ len`, with a `/` at `slash`, a `+` at `plus` and a `;` at
`semicolon`). That invariant is a producer obligation of A1 and A6. Clones have equal
observables. A further invariant law: every `Name` returned with `insensitive = true` has
ASCII-lowercase source bytes. A3-N2 depends on it.

## A3. Equality and order

- **A3-M1 `Mime == Mime`** (`MimeEqContract`): `mimeEq a b`, which holds exactly when
  `a.essence = b.essence` and `a.params = b.params` as sequences. This holds for every
  pair of reachable values. Between two constants the release compares atom numbers, and
  the theorem must show that this agrees with `mimeEq`. The test vectors check that the 32
  constants are pairwise unequal under `mimeEq`; `TEXT_JAVSCRIPT` is the same value as
  `TEXT_JAVASCRIPT`.
- **A3-M2 `cmp`, `partial_cmp`** (`MimeCmpContract`): `mimeCmp`, which compares the
  essence bytes lexicographically, then the parameter sequences lexicographically, each
  parameter by (name bytes, `true`, value bytes, value flag) with `false < true`.
  `partial_cmp` is `Some(cmp)`. The default `lt`/`le`/`gt`/`ge` follow from it. This
  order is crate behaviour **[source: `lib.rs:295–308`]**. Laws: `==` is an equivalence
  (`mimeEq_refl`, `_symm`, `_trans`, proved), `cmp a b = Equal ↔ a == b`
  (`mimeCmp_eq_iff`, proved), `cmp b a = (cmp a b).reverse` (`mimeCmp_swap`, proved), and
  transitivity (`mimeCmp_trans_lt`, a sanity obligation).
- **A3-S1 `Mime == &str` and `&str == Mime`** (intended, `MimeEqStrIntendedContract`):
  `m == s` holds exactly when `from_str(s)` is `Ok(m')` and `m == m'`. This is the same
  `from_str` as A1. Both directions give the same result. Laws: `m == m.as_ref()` always
  holds, and the result is `false` whenever `s` does not parse. **Refuted for the
  release** (F8): `TEXT_PLAIN == "text/plain;"` is false, and
  `"text/plain;".parse::<Mime>()? == "text/plain;"` is false.
  **A3-S1-B (behavioural)**: `relMimeEqStr`. The result is true if the source bytes equal
  `s`. Otherwise, a value without parameters compares by `eq_ignore_ascii_case(source, s)`
  and does not parse; a value with parameters parses `s` and compares
  **[source: `lib.rs:265`]**.
- **A3-N1 `Name == &str` and `&str == Name`**: `nameEqStr`, which is ASCII-case-insensitive
  byte equality when `insensitive` is set and exact equality otherwise. The relation is
  symmetric by construction.
- **A3-N2 derived `Name` `==` and `cmp`**: structural on (`source`, `insensitive`), and
  lexicographic in that order (`nameEq`, `nameCmp`). Law, using the A2 invariant: for two
  API-returned names that are both insensitive, `a == b` holds exactly when
  `a == b.as_str()` does. A value of a non-`charset` parameter never equals a constant,
  even when the bytes are equal (F12, documentation).

## A4. `MimeIter::next`

Premise: `source` is valid UTF-8 (`validUtf8`) and `pos` is a character boundary
(`charBoundary`). `MimeIter::new` (default D5) and every `next` establish it. The adapted
body may replace `chars().next().unwrap().len_utf8()` with a lead-byte width (`utf8Width`).
That substitution is disclosed and is faithful under the premise.

- **A4-S (required, all profiles)** (`MimeIterSafetyContract`): `next` succeeds for every
  input, which covers the absence of panics. In the release, `start + pos` is always a
  character boundary: the offending byte is ASCII or follows an ASCII byte. The new
  cursor is a boundary. `Some` strictly increases `pos`. `None` leaves `pos = len`, or
  leaves it unchanged when it was already at the end, so `next` keeps returning `None`.
  Consequently the iterator yields at most `len` items.
- **A4-I (intended)** (`MimeIterIntendedContract`): the full item sequence from
  `new(src)` is `listItems from_str src`. Split `src` at commas outside quoted strings
  (`\` escapes inside quotes), trim SP and HTAB, drop empty elements, then yield
  `Ok(m)` for an element that parses to `m`, or `Err(element)`. The `Err` payload is the
  trimmed element, a subslice of `src`. **Refuted for the release** (F9, F10). The
  release's own regression test `iterator_skips_whole_unicode_characters` asserts the
  lenient behaviour, so F9 is a design-level finding.
- **A4-B (behavioural)** (`MimeIterBehaviouralContract`): `next src pos` is
  `relIterNext src pos` **[source: `parse.rs:56–101`]**. Parse `src[pos..]`:
  - `Ok` yields `Ok`, and the cursor moves to `len`.
  - `InvalidToken` at relative position `p = 0` skips that whole character and repeats.
  - `InvalidToken` at `p > 0` reparses the prefix `src[pos..pos+p]`. `Ok` yields it, and
    the cursor moves past the invalid character. An error yields `Err(prefix)`, and the
    cursor moves to the invalid byte.
  - Any other error gives `None`, and the cursor moves to `len`.

  The model agreed with the native release on 66,430 enumerated inputs. Its fuel bound is
  the sanity obligation `relIterLoop_fuel`.

## A5. `Params::next`, `Params::size_hint`, `get_param`

- `params()` followed by repeated `next` yields `o.params` in order, each as
  `(Name { name, true }, Name { value, flag })` (`paramNames`), then `None` forever. This
  composes default D7 with `Params::next`. The compact `Utf8` form must yield
  `(CHARSET, UTF_8)` exactly once.
- `size_hint` is `(r, Some(r))`, where `r` is the number of items still to come
  (`paramsSizeHint`). The hint is exact for both representations.
- `get_param::<&str>(s)` returns the value `Name` of the first parameter whose name
  satisfies A3-N1 against `s`, which is case-insensitive (`getParamStr`). Otherwise it
  returns `None`. `get_param::<Name>(n)` uses derived equality, so it matches when
  `n == Name { name, true }` (`getParamName`). Duplicates resolve to the first.

## A6. Constants

- Each of the 32 `Mime` constants in `mimes!`, plus the hidden deprecated
  `TEXT_JAVSCRIPT` (equal to `TEXT_JAVASCRIPT`), has documented string `d`. Its
  observables equal those of `specParse d`, which equal those of `relParse d`, and its
  `as_ref` is `d` (`MimeConstContract`). The test vectors check `fieldObs` of the
  release fields against both parsers for all 32.
- Each of the 38 `Name` constants in `names!` (not 39) is
  `Name { source: d, insensitive: true }` with `d` its documented string. Every `d` is a
  lowercase token.
- The representation invariant of A2 must hold for every constant.

## Adaptation acceptance rules

Allowed, each listed in the profile results:

- `&str` becomes `&[u8]` and `String` becomes `Vec<u8>`. `to_ascii_lowercase` and
  `make_ascii_lowercase` become explicit byte loops. `eq_ignore_ascii_case` and `str ==`
  become byte loops. `str` `Ord` becomes a lexicographic byte loop.
- `bytes().enumerate()` becomes an explicit index. Labelled `continue`/`break` and
  returns inside nested loops are split into helper functions that preserve the order of
  every check and each early exit.
- The `Iterator::find`, `Iterator::eq` and `Iterator::cmp` calls in `get_param`, `eq`
  and `cmp` become explicit loops over `Params::next`.
- `chars().next().unwrap().len_utf8()` becomes a lead-byte width (A4 premise).

Not allowed:

- Changing the accepted language, the order of checks, any error variant or position, or
  the conditions `i > start` and `i == start`.
- Changing the `"*/*"` fast path, the compact-`Utf8` reconstruction offsets, or the
  conditions for choosing between `Utf8`, `Custom` and `None`.
- Changing the atom comparison in `PartialEq for Mime`, or the `source == s` and
  no-parameter shortcuts in `mime_eq_str`.
- Changing machine arithmetic: widening, saturating, or adding or removing a bounds
  check.
- Altering the parts that already extract (default D1–D7). Use them unchanged.

The patch must be recorded against the locked release and checked byte for byte before
extraction. Aeneas, Charon and generated Lean stay unmodified.

## Release correspondence

These obligations are separate from Lean and are not proved by it.

1. Patch identity: the adapted source is the locked release plus the recorded patch.
2. Body correspondence: each adapted function is mapped to the release span it rewrites,
   with every substitution named.
3. Differential evidence: compare the adapted functions with the release API on
   exhaustive inputs up to a stated length, over at least `a A / ; = " SP HTAB + \ , é @`
   and a 4-byte character. Compare all A1 observables, the exact error (through `Debug`),
   the A3 results on pairs, and the A4 item sequences. Run debug and release builds.
4. Standard-library substitutions: the byte loops agree with `to_ascii_lowercase`,
   `eq_ignore_ascii_case`, `str` `Ord` and `len_utf8`.
5. Target width: 64-bit (`aarch64-apple-darwin`).

## Coverage

Categories: **D** means specified for the default profile, **A** means specified for the
adapted profile, and **X** means excluded, with the reason given.

| Public item | Cat. | Contract or reason |
| --- | --- | --- |
| `Mime::type_`, `subtype`, `suffix`, `essence_str` | A | A2 |
| `Mime::get_param::<&str>`, `::<Name>` | A | A5. Other `N: PartialEq<Name>` instances are user code and need their own premise |
| `Mime::params` | D, A | D7 (representation), A5 (sequence) |
| `Clone for Mime` | A | A2: observables preserved (derived; clones `String` and `Vec`) |
| `PartialEq`, `Eq for Mime` | A | A3-M1 |
| `PartialOrd`, `Ord for Mime` | A | A3-M2 |
| `PartialEq<&str> for Mime`, `PartialEq<Mime> for &str` | A | A3-S1 (intended, refuted F8), A3-S1-B |
| `FromStr for Mime` | A | A1 |
| `AsRef<str> for Mime` | A | A2 |
| `Hash for Mime` | X | The hasher state is not modelled. Eq/Hash consistency is native evidence only |
| `Debug`, `Display for Mime` | X | The `Formatter` model discards text. `Display` writes `as_ref()` by source inspection |
| `MimeIter::new` | D | D5 |
| `Iterator::next for MimeIter` | A | A4-S, A4-I (refuted F9/F10), A4-B |
| `Clone for MimeIter` | D | D4 |
| `Debug for MimeIter` | X | Formatter |
| `Name::as_str`, `AsRef<str> for Name` | D | D3 |
| `From<Name> for &str` | A | Returns `n.source`. Prove it in the default profile instead if an extraction includes it unchanged |
| `PartialEq<&str> for Name`, `PartialEq<Name> for &str` | A | A3-N1 |
| Derived `Clone for Name` | D | D4 |
| Derived `Copy for Name` | X | A marker trait with no body; `Clone` covers it |
| Derived `PartialEq`, `Eq`, `PartialOrd`, `Ord for Name` | A | A3-N2 (the derived bodies compare `&str`, which has no Aeneas model) |
| Derived `Hash for Name` | X | Hasher state |
| `Debug`, `Display for Name` | X | Formatter |
| `Iterator::next`, `size_hint for Params` | A | A5 |
| `Debug for Params` | X | Formatter |
| `Display`, `Debug for FromStrError` | X | Formatter |
| `Error::description for FromStrError` | D | D6 |
| `Error::source`, `cause`, `provide` for `FromStrError` | X | Default methods of `dyn Error`, which are not modelled |
| 38 `Name` constants | A | A6 |
| 32 `Mime` constants and `TEXT_JAVSCRIPT` | A | A6 |
| Iterator adaptor methods (`map`, `count`, and so on) on `MimeIter` and `Params` | X | Standard-library defaults, derived from `next` and not separately specified |

Not public API: `parse::ParseError`, with its `Debug`, `Display` and `description`, is in
a private module and not re-exported. `is_token` and `is_restricted_quoted_char` are
private (default D1–D2). `Source`, `ParamSource`, `Indexed`, `ParamsInner`, `__Atoms`,
`mime_eq_str`, `name_eq_str`, `eq_ascii` and `lower_ascii_with_params` are private.
