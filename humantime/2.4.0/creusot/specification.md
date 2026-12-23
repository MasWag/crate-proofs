# humantime 2.4.0 Creusot contracts

The specification agent wrote this document for the Creusot profile. It covers the public
items that the Aeneas profiles leave open or cover only through adapted bodies. The
Aeneas documents stay authoritative for what they state:
[adapted specification](../aeneas/profiles/adapted/specification.md), its model
[SpecModel.lean](../aeneas/profiles/adapted/spec-draft/SpecModel.lean) and
[NOTES](../aeneas/profiles/adapted/spec-draft/NOTES.md) (candidate findings H1–H16,
questions Q1–Q6), and the [default specification](../aeneas/profiles/default/specification.md).
This document does not change them. Contract IDs D*, T*, F* refer to the adapted
specification.

The subject is the release source in `.work/source/src`, unchanged, at default features
on the 64-bit target (`max::SECONDS = 253_402_300_799`). Creusot annotations, model
impls and extern specs are additions outside the release bodies. Any `proof_assert!`,
ghost code or `DeepModel` derive placed in the release source is a source adaptation:
disclose it and keep release correspondence as a separate obligation.

## Conventions

- Pearlite notation: `x@` is the view. A `&str` `s` has `s@ : Seq<char>`, and its UTF-8
  bytes are `s@.to_bytes()` (creusot-std 0.14.0). `u64`, `u32` and `usize` views are
  mathematical integers.
- `std::time::Duration` has `d@ : Int`, the total nanoseconds (creusot-std
  `std/time.rs`, trusted, `0 ≤ d@ ≤ (2^64 − 1)·10^9 + 999 999 999`). `as_secs()@ = d@ / 10^9`
  and `subsec_nanos()@ = d@ % 10^9`.
- Byte offsets in errors: `boff(s, i) = s@.subsequence(0, i).to_bytes().len()` for a
  character index `i`.
- Contracts are total: every listed precondition is stated; a function without one must
  be verified with `#[requires(true)]` and no panic. A precondition must not be added to
  avoid a release panic. Such a panic is a refutation and must be reported with its
  witness.
- Logic models named in §7 (`doc_duration`, `ts_doc_*`, `ts_obs_*`, `ts_value`,
  `days_from_civil`, `fmt_parts`) are Pearlite transcriptions of the Lean definitions of
  the same meaning in `SpecModel.lean`. That two transcriptions agree is a
  specification-equivalence obligation. Track it apart from function goals and from
  release correspondence.

## Trusted standard-library models

| Model | Source | Status |
| --- | --- | --- |
| `Duration@ : Int`, `Duration::new` (requires `secs@ + nanos@ / 10^9 ≤ u64::MAX`; ensures `result@ = secs@·10^9 + nanos@`), `as_secs`, `subsec_nanos`, `checked_*` | creusot-std 0.14.0 `std/time.rs` | present, trusted |
| `PartialEq`, `PartialOrd`, `Ord` for `Duration` agree with `Int` equality and order on `@` | creusot-std generic trait specs over `DeepModel` (`Duration: DeepModel<DeepModelTy = Int>`) | present; the std impl's conformance is trusted |
| `Clone`/`Copy` for `Duration`: `result@ = self@` | generic `Clone` spec plus `Copy` | trusted |
| `Duration::default()@ = 0`, `Duration::ZERO@ = 0` | not in creusot-std 0.14.0 | **open**: needs an extern spec |
| `SystemTime@ : Int`, signed nanoseconds since `UNIX_EPOCH`; `UNIX_EPOCH@ = 0`; `UNIX_EPOCH + d` returns `t` with `t@ = d@`, without panic, for `d@ < 253_402_300_800·10^9`; `t.duration_since(UNIX_EPOCH)` is `Ok(d)` with `d@ = t@` when `t@ ≥ 0`, and `Err` otherwise; `PartialEq`, `Ord`, `Clone`/`Copy` follow `@` | none in creusot-std | **open**: a new trusted model. Its granularity is platform-dependent (100 ns on Windows), so it is stated for the selected Unix targets only |
| `str`: `chars()` with `Chars::as_str`, `as_bytes()` (`result@ = s@.to_bytes()`), `len`, `ends_with(&str)`, `==` with a literal, `&s[a..b]` on character boundaries, `to_owned` | only `len` and `split_at` are in creusot-std 0.14.0 | **open**: needed for the release parsers |
| `char::is_whitespace` (Unicode `White_Space`, 25 code points), `char::to_digit(10)` | none | **open** |
| `fmt::Formatter`, `write!`, `write_str` | not modelled | excluded; a write may return an arbitrary `fmt::Result` |

## 1. `format_duration`, `FormattedDuration::get_ref`, `FormattedDuration: Clone`

- `format_duration(d)`: `result.0@ = d@`. No precondition, no panic.
- `get_ref(&self)`: `*result == self.0`, hence `(*result)@ = self.0@`.
- `Clone::clone` (derived): `result.0@ = self.0@`.
- Excluded: `Debug` and `Display` text, which goes through `fmt::Formatter`.

## 2. Decomposition in `<FormattedDuration as Display>::fmt`

The text is excluded. Two properties can be stated.

1. **No panic (realistic).** For every `self`, `fmt` does not panic, whatever results the
   Formatter calls return. Every division is by a non-zero constant. The `as u32` casts
   receive `hours < 24`, `minutes < 60`, `seconds < 60`, so no value is truncated.
2. **Decomposition (pure property).** With `S = self.0@ / 10^9` and `N = self.0@ % 10^9`,
   the values passed to `item_plural`/`item` are `fmt_parts(S, N) = (Y, Mo, D, h, m, s,
   ms, us, ns)`. They are the unique tuple with
   - `S = Y·31_557_600 + Mo·2_630_016 + D·86_400 + h·3600 + m·60 + s`,
   - `Mo·2_630_016 + D·86_400 + h·3600 + m·60 + s < 31_557_600`,
   - `D·86_400 + h·3600 + m·60 + s < 2_630_016`, `h < 24`, `m < 60`, `s < 60`,
   - `N = ms·10^6 + us·10^3 + ns` with `ms, us, ns < 1000`.

   Consequences: `Mo ≤ 11` and `D ≤ 30`. Stating this about the release body needs an
   add-only `proof_assert!` or a `snapshot!` in `fmt`, which is a disclosed adaptation.
   Without it, prove the property as a logic lemma about the formulas, and keep the
   claim that the body uses them as a correspondence statement checked by reading the
   code.
3. The documented round trip `parse_duration(format_duration(d).to_string()) = Ok(d)`
   needs the Formatter text. It stays the model obligation `format_duration_roundtrip`
   and is not a Creusot target. The `mu` feature changes only the `us`/`µs` spelling.

## 3. `humantime::Duration` (wraps `std::time::Duration`)

The view is `self@ = self.0@`. Giving the wrapper a `View`/`DeepModel` is an addition
outside the bodies.

| Item | Contract |
| --- | --- |
| `Duration::new(v)` (`const fn`) | `result.0@ = v@` |
| `AsRef::as_ref`, `Deref::deref` | `*result == self.0` |
| `From<std Duration> for Duration` | `result.0@ = d@` |
| `From<Duration> for std Duration` | `result@ = val.0@` |
| `FromStr::from_str(s)` | Same outcome as `parse_duration(s)` (§7.1) with `Ok(d)` mapped to `Ok(Duration(d))`. It inherits every refutation of §7.1, including the panic witness. |
| derived `Clone`; `Copy` | `result@ = self@`; marker |
| derived `PartialEq::eq`; `Eq` | `result = (self@ = other@)`; marker |
| derived `PartialOrd::partial_cmp`, `Ord::cmp` | `Some`/plain comparison of `self@` and `other@` as integers |
| derived `Default::default` | `result@ = 0`; needs the open `Duration::default` model |
| derived `Hash`; `Debug`; `Display` | excluded: the hasher state is not modelled; Formatter |

## 4. `Timestamp` (wraps `SystemTime`)

All rows rely on the open `SystemTime` model. The view is `self@ = self.0@`.

| Item | Contract |
| --- | --- |
| `AsRef::as_ref`, `Deref::deref` | `*result == self.0` |
| `From<SystemTime> for Timestamp`, `From<Timestamp> for SystemTime` | identity on the field (`@` preserved) |
| `FromStr::from_str(s)` | Same outcome as `parse_rfc3339_weak(s)` (§7.2) with `Ok(t)` mapped to `Ok(Timestamp(t))` |
| derived `Clone`; `Copy` | `result@ = self@`; marker |
| derived `PartialEq`; `Eq`; `PartialOrd`; `Ord` | equality and order of `self@` as integers |
| derived `Hash`; `Debug`; `Display` | excluded: hasher; Formatter. The `Display` body is F1 (Aeneas adapted) plus H16 |

## 5. `format_rfc3339*` constructors, `Rfc3339Timestamp::get_ref`, `Clone`

- `format_rfc3339(t)`, `_seconds`, `_millis`, `_micros`, `_nanos`: `result.0 == t` and
  `result.1` is `Smart`, `Seconds`, `Millis`, `Micros`, `Nanos` respectively. No
  precondition (any `SystemTime`, pre-epoch included).
- `get_ref(&self)`: `*result == self.0`.
- derived `Clone`: `result.0 == self.0 ∧ result.1 == self.1`. `Precision`'s derived `Clone`
  is the identity.
- Excluded: `Debug`; `Display` text (Formatter). By the adapted specification, F1/F2 cover
  the body after `duration_since`. The `expect` panic for `self.0@ < 0` is H16; a Creusot
  no-panic contract for `fmt` with `requires(true)` is **expected FALSE** (witness
  `UNIX_EPOCH − 1 s`). It is not a target here.

## 6. Error types

- `DurationError::eq` (derived): `true` exactly when both values are the same variant and
  every field is equal. For `UnknownUnit` that is `start@`, `end@`, `value@`, and
  `unit@ : Seq<char>` (the `String` view). No precondition.
- `DurationError::clone` (derived): same variant and fields; `result.unit@ = self.unit@`.
- `TimestampError` `eq`/`clone`: same variant / identity. The Aeneas default profile
  covers these (`date::Error`); no Creusot obligation unless the primary wants both.
- Excluded: `Display`, `Debug` (Formatter); `std::error::Error` (`dyn`, default methods).

## 7. Release parsers

### 7.1 `parse_duration(s: &str) -> Result<Duration, DurationError>`

No premise: `s@` is a character sequence, so the UTF-8 premise of the adapted profile holds
by construction. Contracts, in order of realism:

| ID | Contract | Creusot status |
| --- | --- | --- |
| C-D-safe | No panic, `#[requires(true)]` | **Expected FALSE.** The only failing goal should be the `Duration::new` precondition in `add_current` (`duration.rs:301`). Witness H1: `"18446744073709551615s 1000ms"`. Report it refuted and do not add a precondition. Separately proving that every other goal holds (all checked arithmetic, slicing on boundaries, `c as u64 - '0'`) is realistic and useful. |
| C-D-err | Error payload bounds: `InvalidCharacter(o)` and `NumberExpected(o)` give `o ≤ s.len()` on a character boundary; `NumberExpected(o)` gives `o < s.len()`; `UnknownUnit{start, end, unit, value}` gives `start ≤ end ≤ s.len()` on boundaries, `unit@` the characters between, and only unit characters (ASCII letters, `µ`) in `unit@`; `Empty` holds exactly when every character of `s@` is whitespace | realistic, expected TRUE. `InvalidCharacter(s.len())` does occur (`"1. "`, H2) |
| C-D-zero | `s@ == ['0']` gives `Ok(d)` with `d@ = 0` | realistic, TRUE |
| D3 | soundness: no whitespace inside a number (`ws_in_number(s@)` false) and `Ok(d)` imply `doc_duration(s@) = Ok(d@)`; errors other than `NumberOverflow` are the documented ones (with the release `NumberExpected` offset) | TRUE; needs the `doc_duration` transcription (large) and the open `str`/`char` models |
| D4 | completeness on `simple_spans(s@)`: `doc_duration(s@) = Ok(v)` implies `Ok(d)` with `d@ = v` | TRUE; same cost as D3 |
| D1 | `result` equals `doc_duration(s@)` | **Expected FALSE** (H1–H8) |
| D2 | totality | **Expected FALSE** (= C-D-safe, H1) |

### 7.2 `parse_rfc3339(s)`, `parse_rfc3339_weak(s)` → `Result<SystemTime, TimestampError>`

The value of `Ok(t)` is `t@ = secs·10^9 + nanos` where `(secs, nanos)` is the adapted
model value, i.e. `UNIX_EPOCH + Duration::new(secs, nanos)`. Let `b = s@.to_bytes()`.

| ID | Contract | Creusot status |
| --- | --- | --- |
| C-T-safe | No panic, `#[requires(true)]`, both functions | realistic, **expected TRUE**: every index is behind a length check; in the fraction loop `b.len() − 6` has `len ≥ 21`; `nanos < 10^9`; `total ≤ 253_402_300_799`, so `Duration::new` and `UNIX_EPOCH + d` hold under the trusted models |
| T1 | canonical success: `b = ts_text(sep, y, mo, d, h, mi, se, frac, off)` with the canonical separators/offsets and valid fields gives `Ok(t)`, `t@ = ts_value(...)` | realistic, TRUE; needs `days_from_civil` in Pearlite and the `to_digit`, `as_bytes`, `ends_with` models |
| T2 | out-of-range fields with correct shape give `Err(OutOfRange)` | realistic, TRUE |
| T4 | `result = ts_obs_strict(b)` / `ts_obs_weak(b)` (behaviour record) | realistic, TRUE; byte-positional, no loop invariant except the fraction scan |
| T3 | `result = ts_doc_strict(b)` / `ts_doc_weak(b)` | **Expected FALSE** (H10–H15; e.g. weak `"1970-01-01 00:00:00.5+05:30"` returns `Ok` with `t@ = 5·10^8`) |
| C-T-sub | every `Ok` from `parse_rfc3339` is also returned by `parse_rfc3339_weak` (doc item 3) | TRUE by the body (`parse_rfc3339` calls `parse_rfc3339_weak`) |

`is_leap_year` and `two_digits` are private helpers. Give them contracts as lemmas
(`is_leap_year(y) = is_leap(y@)`; `two_digits(b1, b2)` is `Ok(10·d1 + d2)` when both are
ASCII digits and `Err(InvalidDigit)` otherwise). 32-bit targets are excluded.

## Priority

1. C-T-safe and T1/T2: the parser and calendar core, realistic.
2. C-D-safe: everything except the refuted `Duration::new` goal, and report the
   refutation with witness H1. Then C-D-err and C-D-zero.
3. §§1, 3, 4, 5, 6: identity, view and derive contracts (cheap; §4 depends on the open
   `SystemTime` model).
4. §2 no-panic and the decomposition lemma.
5. D3/D4/T4 if the `str`/`char` models and the Pearlite transcriptions are in place.

## Open questions

- O1. The `SystemTime`, `str`/`Chars`, `char::is_whitespace`/`to_digit` and
  `Duration::default` models are new trusted extern specs. Each needs a written
  justification against the pinned toolchain's std source before any proof that uses it
  counts.
- O2. Whether the Creusot profile may add `DeepModel`/`View` impls for the wrappers and
  `proof_assert!`s in release bodies. The Aeneas profiles keep release bodies unchanged;
  this document assumes additions are allowed outside function bodies only.
