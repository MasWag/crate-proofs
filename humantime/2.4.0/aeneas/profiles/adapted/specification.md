# humantime 2.4.0 adapted-profile contracts

The specification agent wrote this document from the crate documentation, RFC 3339 and
the public API, independently of proof work. The executable model is
[spec-draft/SpecModel.lean](spec-draft/SpecModel.lean) (Lean core only; it compiles with
Lean 4.35.0 and its `#guard` test vectors pass). The discrepancies noticed while writing it
are in [spec-draft/NOTES.md](spec-draft/NOTES.md). The release bodies that extract unchanged
are specified in the [default specification](../default/specification.md).

Sources: release `.work/source/src/{lib,duration,date,wrapper}.rs` and `README.md`;
adapted bodies after the banner "Adapted bodies for the Aeneas `adapted` verification
profile" in `.work/adapted-dev/src/{duration,date}.rs`;
[RFC 3339](https://www.rfc-editor.org/rfc/rfc3339) §4.3, §5.6 (grammar and its note on
lower-case `t`/`z`) and §5.7.

## What a theorem in this profile is about

The subject of every theorem here is an adapted function, an add-only byte-slice rewrite of
a release body. A closed theorem establishes the contract for that adapted function. It
establishes the release API only together with the obligations in
[Release correspondence](#release-correspondence), which Lean does not check. No public
API may be marked verified on the strength of an adapted theorem alone.

| Adapted function | Release body | What differs |
| --- | --- | --- |
| `parse_duration_adapted(s: &[u8])` | `parse_duration(&str)` | `s` is the UTF-8 bytes of the `&str`; `Chars` by `next_char_adapted`; `char::is_whitespace` by the `White_Space` table `is_whitespace_adapted`; `std::time::Duration` by `DurationAdapted` and `Duration::new` by `duration_new_adapted`; the `'outer` loop by separate scan functions; `Unit::from_str` by byte comparison; the `String` in `UnknownUnit` by bytes |
| `duration_from_str_adapted` | `<wrapper::Duration as FromStr>::from_str` | the newtype wrap is dropped |
| `parse_rfc3339_adapted`, `parse_rfc3339_weak_adapted` | `parse_rfc3339`, `parse_rfc3339_weak` | result is the duration since `UNIX_EPOCH` instead of a `SystemTime`; `str` helpers by byte tests |
| `timestamp_from_str_adapted` | `<wrapper::Timestamp as FromStr>::from_str` | as above, newtype dropped |
| `format_rfc3339_adapted(secs, nanos, precision)` | `<Rfc3339Timestamp as Display>::fmt` after `duration_since(UNIX_EPOCH)` | returns the buffer and last index instead of calling `Formatter::write_str`; `None` for `Err(fmt::Error)`; `Precision` by a code 0–4 |

## Conventions

- `⟦s⟧` is the list of byte values of a slice. A `DurationAdapted { secs, nanos }` denotes
  `secs · 10^9 + nanos` nanoseconds; a model value `v : Nat` is returned as
  `secs = v / 10^9`, `nanos = v % 10^9`. `ErrorAdapted` maps to `DErr` field by field
  (`UnknownUnit.unit` is the byte vector); `date::Error` maps to `TErr`.
- Contracts are total success in the Aeneas sense: for every input in the stated domain,
  `f input = ok out` with the stated property. A Rust `Err` is an `ok` outcome carrying the
  exact error value. A panic or failed machine operation (`fail`) is never acceptable,
  except in a contract that is explicitly a panic characterization or a refutation.
- Premises are exactly those written. The only representation premise in this profile is
  the `&str` invariant `ValidUtf8 ⟦s⟧` for the duration parser (model: `decodeAt`, Unicode
  Table 3-7). The timestamp parsers take every byte slice. The formatter takes the
  `Duration` invariant `nanos < 10^9` and a precision code `≤ 4` (the only codes the five
  public constructors produce).
- Offsets count bytes from 0 of the argument.
- Labels: **doc** follows the documentation or RFC; **release** is an undocumented detail
  (error payload or precedence) fixed from the release source; **observed** is a model of
  release behaviour that deviates from **doc**. An observed model is a behaviour record,
  never a contract by itself.
- **Expected FALSE** marks a contract the release is expected to violate. The proof agent
  must report it as refuted with a concrete counterexample (the NOTES witnesses), must not
  weaken it, and may additionally prove the labelled behaviour record.
- Target: 64-bit (`max::SECONDS = 253_402_300_799`); 32-bit non-Windows targets are out of
  scope. Default features (the `mu` feature affects only `format_duration`).

## Model summary

| Model | Meaning |
| --- | --- |
| `isLeap`, `daysInMonth`, `daysBeforeYear` (sum over years), `daysBeforeMonth`, `daysFromCivil`, `ValidDate` | proleptic Gregorian calendar from 1970 |
| `CivilOf secs c` | `c` is the valid civil time with `daysFromCivil·86400 + h·3600 + m·60 + s = secs`, `h<24`, `m<60`, `s<60`; unique (`civilOf_unique`) |
| `civilOfSecs` | executable witness (`civilOfSecs_spec`) |
| `render secs nanos prec` | RFC 3339 text the formatter must write |
| `tsText`, `FieldsOK`, `FracOK`, `TsWellFormed`, `TsDenotes`, `tsValue` | grammar of the accepted timestamp language and its value |
| `parseStrictDoc`, `parseWeakDoc` | documented parser outcome, including errors |
| `parseStrictObs`, `parseWeakObs` | observed release outcome |
| `durationModel m`, `durationDoc = durationModel docMode`, `durationObs = durationModel releaseMode` | duration grammar and value; `Mode` switches R1–R8 are the release deviations |
| `WsInNumber`, `SimpleSpans` | premises that exclude deviation classes R1 and R3–R8 |

## Targets in priority order

Priority 1 contracts are the ones to close first; they carry the algorithmic content
(calendar arithmetic, field validation, exact duration values). Priority 2 contracts are
exact behaviour records. Expected-false contracts need a refutation, not a proof.

### F. Formatter — `format_rfc3339_adapted` (priority 1, expected TRUE)

Domain: `secs : u64`, `nanos : u32`, `prec : u8`.

- **F1.** If `secs < 253_402_300_800`, `nanos < 10^9` and `prec ≤ 4`, the result is
  `ok (some (buf, off))` with `off < 30` and `⟦buf⟧.take (off + 1) = render secs nanos prec`.
- **F2.** If `secs ≥ 253_402_300_800`, the result is `ok none`, for every `nanos` and `prec`.

`render` (doc): `YYYY-MM-DDThh:mm:ss`, each field zero-padded, of `civilOfSecs secs`, then
the fraction, then `Z`. Fraction by code: 0 (`format_rfc3339`, "smart") none when
`nanos = 0`, else `.` and nine digits; 1 (`_seconds`) none; 2 (`_millis`) `.` and
`nanos / 10^6` in three digits; 3 (`_micros`) six digits of `nanos / 10^3`; 4 (`_nanos`) nine
digits. Lower digits are truncated. `render` is also characterised relationally:
`RenderSpec` uses only `CivilOf`, and `render_spec` links the two. `parse_render` states the
round trip with the documented parser.

F1 is the core calendar theorem: the release's 400/100/4-year cycle arithmetic must agree
with the year-by-year summation model on all `2.5·10^11` inputs. Closing F1 by case
analysis on finitely many sample points is not acceptable.

### T. Timestamp parsing — `parse_rfc3339_adapted`, `parse_rfc3339_weak_adapted`

Domain: every byte slice `s` (stronger than the release's `&str`).

The documented language (`TsWellFormed`): `tsText sep y mo d h mi se frac off` with
four-digit year 1970–9999, valid month and day (`ValidDate`), hour ≤ 23, minute ≤ 59,
second ≤ 60, an optional `.` followed by at least one digit, and

- strict: `sep ∈ {T, t}`, `off ∈ {Z, z, +00:00, -00:00}`;
- weak: `sep ∈ {T, t, space}`, `off ∈ {none, Z, z, +00:00, -00:00}`.

Value (`tsValue`, doc): seconds `daysFromCivil y mo d · 86400 + h·3600 + mi·60 + min(se, 59)`
and nanoseconds the first nine fraction digits, right-padded with zeros. The leap second
`:60` mapped to `:59` and truncation of digits after the ninth are **release** choices
(unit test `leap_second`); both are consistent with the documentation. Years before 1970
are rejected with `OutOfRange` (**release**; see NOTES Q2).

- **T1 (priority 1, expected TRUE).** Completeness on the canonical sub-language. For all
  fields with `FieldsOK` and `FracOK`:
  - strict: `parse_rfc3339_adapted (tsText 'T' … frac off) = ok (Ok v)` for
    `off ∈ {Z, +00:00}`;
  - weak: `parse_rfc3339_weak_adapted (tsText sep … frac off) = ok (Ok v)` for
    `sep ∈ {T, space}`, `off ∈ {none, Z, +00:00}`;

  where `v = tsValue y mo d h mi se (frac.getD [])`, and in particular `v.secs ≤ 253_402_300_799`
  and `v.nanos < 10^9`.
- **T2 (priority 1, expected TRUE).** Rejection of out-of-range fields: for every `s` of
  length ≥ 20 (strict: with byte 10 `T` and ending in `Z` or `+00:00`; weak: length ≥ 19)
  whose separators are in place and whose 14 digit positions are ASCII digits, if the
  fields violate `FieldsOK` the result is `ok (Err OutOfRange)`. This is the part of
  T3/T4 that carries the calendar validity check; it follows from T4.
- **T3 (expected FALSE).** Documented contract:
  `parse_rfc3339_adapted s = ok (parseStrictDoc s)` and
  `parse_rfc3339_weak_adapted s = ok (parseWeakDoc s)` for every `s`. The model lemmas
  `parseStrictDoc_ok_iff` / `parseWeakDoc_ok_iff` say that success is exactly
  `TsDenotes`. Errors (release precedence): length or separator problems (strict: also a
  byte 10 that is not `T`/`t`, or no accepted offset at the end, checked first) give
  `InvalidFormat`; then any non-digit in positions 0–3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18
  gives `InvalidDigit`; then any field out of range gives `OutOfRange`; then the suffix
  from byte 19: a non-digit inside the fraction, or a `Z` not at the end, or a `+` not
  six bytes from the end gives `InvalidDigit`; every other suffix outside the language
  gives `InvalidFormat`. Witnesses of falsity: NOTES H10–H15.
- **T4 (priority 2, expected TRUE, behaviour record).**
  `parse_rfc3339_adapted s = ok (parseStrictObs s)` and
  `parse_rfc3339_weak_adapted s = ok (parseWeakObs s)` for every `s`. With T4, T1 follows
  from `weak_doc_canonical_obs`, and the errors of T3 and T4 coincide wherever both reject
  and byte 10 is not `t` (`weak_err_agree`).
- **T5.** `timestamp_from_str_adapted s = parse_rfc3339_weak_adapted s` for every `s`; so
  T1 (weak), T3 (weak, expected FALSE) and T4 (weak) transfer to `Timestamp::from_str`.
- `parseStrictDoc_ok_weak`: whatever the strict contract accepts, the weak one accepts with
  the same value (doc item 3 of `parse_rfc3339_weak`).

### D. Duration parsing — `parse_duration_adapted`

Domain: `ValidUtf8 ⟦s⟧`. No length premise.

Documented grammar and value (`durationDoc`, see the model header of §4): optional
whitespace, then one or more spans `digits [. digits] ws* unit`, separated by optional
whitespace, then optional whitespace. Whitespace is Unicode `White_Space`. Units and
scales (doc, plus spellings from `Unit::from_str`, **release**): `nanos nsec ns` 1 ns;
`usec us µs` 10^3 ns; `millis msec ms` 10^6 ns; `seconds second secs sec s` 1 s;
`minutes minute min mins m` 60 s; `hours hour hr hrs h` 3600 s; `days day d` 86 400 s;
`weeks week wk wks w` 604 800 s; `months month M` 2 630 016 s; `years year yr yrs y`
31 557 600 s. The exact input `0` is zero (**release**, test `allow_0_with_no_unit`; ` 0`
and `0 ` need a unit). The value is the exact sum of `number × scale`.

Errors, first problem in reading order (spans are evaluated left to right, and span k is
evaluated before span k+1 is scanned):

- `Empty`: the input is empty or only whitespace (doc).
- `NumberExpected(o)`: a span must start and the first non-whitespace character at `o` is
  not a digit (doc: `o` is the offset of the erroneous character).
- `InvalidCharacter(o)`: a character that is not a digit, whitespace, `.` or unit
  character inside a number, after a number, or inside a unit word, at `o`; a `.` not
  immediately followed by a digit, at the `.` (**release** payload choice: `1.s`, `1..s`,
  `1.` give the `.`).
- `UnknownUnit { start, end, unit, value }`: the unit word `s[start..end]` is not in the
  table; `value` is the integer part (**release**). A missing unit has `start = end` at the
  end of input (`123`, `12 `) or at the digit that follows the number after whitespace
  (`1 2s` gives `2, 2`, doc: a number cannot continue after whitespace).
- `NumberOverflow`: an integer literal above `u64::MAX` (detected at the digit that makes it
  too large, **release** precedence), a span whose value is not a whole number of
  nanoseconds (doc: "values below 1ns are not supported"), a sub-second span whose integer
  part exceeds `u64::MAX` ns (doc: the documented limit for sub-second units, made
  precise), or a running total above `Duration::MAX`.

Contracts:

- **D1 (expected FALSE).** `parse_duration_adapted s = ok r` with `r` the value of
  `durationDoc ⟦s⟧` (which is never `none` on valid UTF-8: `doc_total`). Witnesses: NOTES
  H1–H8.
- **D2 (expected FALSE, refutation of totality).** For every valid UTF-8 `s`,
  `parse_duration_adapted s ≠ fail`. Refute with `s = "18446744073709551615s 1000ms"`
  (H1): `duration_new_adapted(u64::MAX, 1_000_000_000)` panics.
- **D3 (priority 1, expected TRUE). Soundness.** For valid UTF-8 `s` with
  `¬ WsInNumber ⟦s⟧`:
  - if the result is `ok (Ok d)` then `durationDoc ⟦s⟧ = some (ok ⟦d⟧)`: every duration the
    release returns is the exact documented value;
  - if the result is `ok (Err e)` and `e ≠ NumberOverflow` then
    `durationModel docModeNE ⟦s⟧ = some (err e)`: the error is the documented one, except
    that a `NumberExpected` offset is where the scan for the span began (R2, H3);
  - if the result is `fail` then `durationDoc ⟦s⟧ = some (err NumberOverflow)`.
- **D4 (priority 1, expected TRUE). Completeness on simple input.** For valid UTF-8 `s`
  with `¬ WsInNumber ⟦s⟧` and `SimpleSpans ⟦s⟧`, if `durationDoc ⟦s⟧ = some (ok v)` then
  `parse_duration_adapted s = ok (Ok ⟦v⟧)`. `SimpleSpans`: every fraction has at most 9
  digits (8 for minute units), no fraction on a nanosecond unit, fractions of h/d/w/M/y
  are whole seconds, and a sub-second span's integer part is at most
  `u64::MAX − 999 999 999` ns. All five documentation examples and all 96 successful
  `parse_duration` unit-test inputs are in this domain and agree in both models (checked
  by evaluation). The premise is sufficient, not necessary.
- **D5 (priority 2, expected TRUE, behaviour record).** For valid UTF-8 `s`:
  `durationObs ⟦s⟧ = some r → parse_duration_adapted s = ok r`, and
  `durationObs ⟦s⟧ = none → parse_duration_adapted s = fail`. D3 and D4 follow from D5 and
  the model lemmas `obs_ok_sound`, `obs_err_sound`, `obs_panic_doc`,
  `obs_complete_simple`; proving D3/D4 directly is equally acceptable.
- **D6.** `duration_from_str_adapted s = parse_duration_adapted s` for every `s`.

The release deviation switches (all on in `releaseMode`, all off in `docMode`):

| Switch | Release behaviour | NOTES |
| --- | --- | --- |
| R1 | whitespace inside a number is skipped (`1 2s` is 12 s) | H2 |
| R2 | `NumberExpected` offset is the start of the whitespace run | H3 |
| R3 | a 20th fraction digit is `NumberOverflow` | H4 |
| R4 | any fraction of `ns` is `NumberOverflow` (`1.0ns`) | H5 |
| R5 | fraction numerator × factor must fit `u64` (`0.999999999min`) | H6 |
| R6 | fractions of h/d/w/M/y must be whole seconds (`0.0001h`) | H7 |
| R7 | sub-second accumulator overflow (`1ns 18446744073709551615ns`) | H8 |
| R8 | `Duration::new` panic at exactly `2^64` s | H1 |

### Wrappers and default-profile items

- `duration_from_str_adapted` (D6) and `timestamp_from_str_adapted` (T5) are equalities.
- `date::Error` `eq`, `clone` and `date::is_leap_year`: see the default specification.

### Proof-effort guidance

Investigate extraction of `format_rfc3339_adapted` (F1) and the duration scan loops first;
they are the core algorithms. The tokenizer-plus-evaluator shape of `durationModel` does
not follow the release loop structure; a loop invariant relating the release state
(`pos`, `n`, `frac`, `out`) to "spans tokenized so far and their evaluated sum" is
expected. Proving model-level lemmas marked `sorry` in `SpecModel.lean` is part of the
work when a contract depends on them; they must be proved, not assumed.

## Trusted models

These are trusted, not proved, and each must be listed in the results.

1. `duration_new_adapted` models `core::time::Duration::new`: for `nanos < 10^9` the pair
   unchanged; otherwise carry `nanos / 10^9` into `secs` and panic on `u64` overflow
   ("overflow in Duration::new"). Checked by reading the pinned toolchain's
   `core/src/time.rs`.
2. `DurationAdapted { secs, nanos }` stands for `std::time::Duration` through `as_secs`,
   `subsec_nanos`, `Duration::ZERO` and the `Ok` value of the parsers.
3. UTF-8: the duration contracts assume `ValidUtf8`, the `&str` invariant. The model
   `decodeAt` is Unicode Table 3-7; `next_char_adapted` is assumed to agree with
   `Chars::next` on valid UTF-8, including the byte offset
   `src.len() - iter.as_str().len()`.
4. Whitespace: the model `isWS` lists the 25 `White_Space` code points. That this set is
   `char::is_whitespace` for the pinned toolchain's Unicode version is trusted.
5. `SystemTime`: a parsed `SystemTime` is represented by its duration since `UNIX_EPOCH`;
   `UNIX_EPOCH + Duration::new(secs, nanos)` is assumed representable and not to panic for
   `secs ≤ 253_402_300_799` on the supported targets, and `duration_since(UNIX_EPOCH)` of it
   returns the same duration.

## Release correspondence

Separate from the Lean proofs; native differential comparison is evidence, not proof.

1. Patch identity: the adapted source is the locked release plus the recorded add-only
   patch; the release bodies are unchanged.
2. Body correspondence: each adapted function above names its release span and lists its
   substitutions (the banner comments in the adapted files). The `0` fast path
   (`s == "0"` versus `len == 1 && s[0] == b'0'`), the scan order, every early exit, every
   checked operation and the `>` (not `>=`) carry test in `add_current` must be kept.
3. Differential evidence: compare each adapted function with its release API on complete
   enumerations and on the NOTES witnesses, comparing complete results including error
   fields and panics, in debug and release profiles. The specification agent's scratch
   comparison of the observed models with the release (31 052 duration inputs, 59 632
   timestamp inputs, 3 007 × 5 formatter inputs, debug only) found no mismatch; it is a
   model check, not correspondence evidence for the adapted code.
4. Formatter: the release writes `buf[..=offset]` through `str::from_utf8(..).expect(..)`
   and `f.write_str`. The `expect` cannot fail because `render` is ASCII (consequence of
   F1); `write_str` ignores width, fill and precision flags, so `to_string()` equals
   `render`. `Rfc3339Timestamp`'s `duration_since(UNIX_EPOCH).expect(..)` (panics before
   the epoch) and the `Err(fmt::Error)` path (which makes `to_string()` panic) are outside
   the adapted function; see NOTES H16.
5. `Precision` codes: `format_rfc3339` 0, `_seconds` 1, `_millis` 2, `_micros` 3, `_nanos` 4.
6. Specification equivalence (`doc` versus `observed`) is tracked by the model lemmas and
   NOTES; it is separate from equivalence of adapted and release code and from closed
   function goals.

## API table (every public item)

Contract IDs refer to the sections above; "default" is the default specification.
Exclusion classes: **fmt** — output only through `fmt::Formatter`, not modelled;
**std** — behaviour is that of an opaque standard-library type held in a field (derived or
delegating impl, no crate logic); **marker** — no code; **dyn** — `std::error::Error`
with default methods only.

| Item | Intended contract | Status |
| --- | --- | --- |
| `parse_duration(&str)` | D1–D5 via `parse_duration_adapted` | adapted; D1, D2 expected FALSE |
| `format_duration(Duration) -> FormattedDuration` | wraps the value | excluded: std (constructor only) |
| `FormattedDuration::get_ref` | returns the wrapped `Duration` | excluded: std |
| `FormattedDuration: Display` | text `formatDurationModel`; doc guarantee `parse(format(d)) = d` (`format_duration_roundtrip`) | excluded: fmt (model obligation stated, not a profile theorem) |
| `FormattedDuration: Debug, Clone` | derived | excluded: std |
| `DurationError` (`duration::Error`) variants | payload meanings as in D | via D |
| `DurationError: Display` | messages | excluded: fmt |
| `DurationError: StdError` | default methods | excluded: dyn |
| `DurationError: Debug` | derived | excluded: fmt |
| `DurationError: PartialEq, Clone` | structural equality, identity (contains `String`) | not targeted; `ErrorAdapted` mirrors it |
| `parse_rfc3339(&str)` | T1–T4 via `parse_rfc3339_adapted` | adapted; T3 expected FALSE |
| `parse_rfc3339_weak(&str)` | T1–T4 via `parse_rfc3339_weak_adapted` | adapted; T3 expected FALSE |
| `format_rfc3339`, `format_rfc3339_seconds`, `_millis`, `_micros`, `_nanos` | build `Rfc3339Timestamp` with precision code 0–4 | constructors: excluded std; observable through `Display` |
| `Rfc3339Timestamp: Display` | F1, F2 on `duration_since(UNIX_EPOCH)` | adapted body; pre-epoch panic excluded (H16) |
| `Rfc3339Timestamp::get_ref` | returns the wrapped `SystemTime` | excluded: std |
| `Rfc3339Timestamp: Debug, Clone` | derived | excluded: std/fmt |
| `TimestampError` (`date::Error`) variants | meanings as in T3 | via T |
| `TimestampError: PartialEq` | structural equality | default |
| `TimestampError: Clone` | identity | default |
| `TimestampError: Copy` | — | marker |
| `TimestampError: Display` | messages | excluded: fmt |
| `TimestampError: StdError` | default methods | excluded: dyn |
| `TimestampError: Debug` | derived | excluded: fmt |
| `Duration::new(StdDuration)` (`const fn`) | wraps the value | excluded: std |
| `Duration: AsRef<StdDuration>, Deref` | reference to the field | excluded: std |
| `From<Duration> for StdDuration`, `From<StdDuration> for Duration` | identity on the field | excluded: std |
| `Duration: FromStr` | D6, then D1–D5 | adapted |
| `Duration: Display` | `format_duration(self.0)` | excluded: fmt |
| `Duration: Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default` | derived from `std::time::Duration` | excluded: std |
| `Timestamp: AsRef<SystemTime>, Deref` | reference to the field | excluded: std |
| `From<Timestamp> for SystemTime`, `From<SystemTime> for Timestamp` | identity on the field | excluded: std |
| `Timestamp: FromStr` | T5, then weak T1–T4 | adapted |
| `Timestamp: Display` | `format_rfc3339(self.0)`, i.e. F1 with code 0 | adapted body via F; fmt part excluded |
| `Timestamp: Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash` | derived from `SystemTime` | excluded: std |
| `adapted` module, `DurationAdapted`, `ErrorAdapted`, `*_adapted` | — | not release API (`#[doc(hidden)]`, adapted source only) |

## Coverage ledger

| API | Required theorem | Profile | Does not establish |
| --- | --- | --- | --- |
| `date::is_leap_year`, `date::Error` `eq`/`clone` | default spec | default | anything else |
| `Rfc3339Timestamp: Display` (5 precisions) | F1, F2 | adapted | `SystemTime` conversion; pre-epoch panic; `Formatter` |
| `parse_rfc3339`, `parse_rfc3339_weak`, `Timestamp::from_str` | T1, T2, T4, T5 (T3 refuted) | adapted | `SystemTime` construction; 32-bit targets |
| `parse_duration`, `Duration::from_str` | D3, D4, D5, D6 (D1, D2 refuted) | adapted | inputs with whitespace inside numbers (R1) beyond D5; std `Duration` |
| `format_duration` / `Display` impls | none | — | everything; model obligation only |
| derives, conversions, accessors | none | — | excluded as listed |
