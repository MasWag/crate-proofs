# Release-behaviour discrepancies noticed while specifying

Written by the specification agent on 2026-12-14 from the locked release source
`.work/source/src` and the crate documentation. These are candidate findings. None has a
record under `verification/findings/`, and none was reported upstream.

## Native probe

A throwaway Cargo project in the session scratchpad depended on the untouched release by
path and ran from `/private/tmp` with `cargo +1.94.1 --offline`, debug profile,
`aarch64-apple-darwin`. It caught panics with `catch_unwind`. Every input below was run
there; the outputs quoted are what it printed. The same probe produced the corpora used to
check the `observed` models in `SpecModel.lean` (31 052 duration inputs, 59 632 timestamp
inputs, 3 007 × 5 formatter inputs; no mismatch). The release profile was not run. Nothing
of the probe is kept in the repository; the primary should move anything worth keeping
into `verification/native/`.

The adapted functions were not run. That each witness behaves the same through the adapted
body is a release-correspondence check, not something established here.

## Duration parser (`parse_duration`, `Duration::from_str`)

### H1. Panic in `Duration::new` at exactly 2^64 seconds (switch R8) — refutes D1, D2

- Input: `"18446744073709551615s 1000ms"`. Also `"18446744073709551615s1000ms"`,
  `"18446744073709551615s 500ms 500ms"`, `"18446744073709551615s 0.5s 0.5s"`.
- Expected (doc): `Err(NumberOverflow)`; the value exceeds `Duration::MAX`.
- Release: panics with "overflow in Duration::new".
- Cause: `add_current` (`duration.rs:294`) carries nanoseconds only when
  `nsec > 1_000_000_000`, so exactly `1_000_000_000` reaches `Duration::new(u64::MAX, 1e9)`,
  whose own carry overflows. `>=` would make the checked add report `NumberOverflow`.
- Reach: any caller that parses untrusted text (`humantime::Duration::from_str`,
  humantime-serde). A panic on input is the main severity.

### H2. Whitespace inside a number is ignored (R1) — refutes D1

- Inputs and release results: `"1 2s"` → 12 s; `"1.5 5s"` → 1.55 s; `"1 .5s"` → 1.5 s;
  `"1. 5s"` → 1.5 s; `"10 20s"` → 1020 s.
- Expected (doc: "each time span is an integer number and a suffix"): an error. The model
  gives `UnknownUnit { start: 2, end: 2, unit: "", value: 1 }` ("time unit needed") for
  `"1 2s"` and `InvalidCharacter(1)` for `"1. 5s"`.
- Cause: the number and fraction loops (`duration.rs:132`, `:209`) `continue` on
  whitespace. A missing unit between two numbers is silently merged into one number.
- Also changes error offsets: `"1. s"` gives `InvalidCharacter(3)` (the `s`), while
  `"1.s"` gives `InvalidCharacter(1)` (the `.`).

### H3. `NumberExpected` offset points before the offending character (R2) — refutes D1

- Inputs: `"  x"` → `NumberExpected(0)` (the `x` is at 2); `"1s  x"` → `NumberExpected(3)`
  (the `x` is at 4). `"1s x"` → 3 is correct.
- Expected (field documentation: "byte offset of the errorneous character"): 2 and 4.
- Cause: `parse_first_char` (`duration.rs:173`) records the offset before skipping
  whitespace.

### H4. Fractions of 20 or more digits overflow even when exact (R3) — refutes D1

- Input: `"1.00000000000000000000s"` (20 zeros) → `NumberOverflow`;
  `"1.0000000000000000000s"` (19 zeros) → 1 s.
- Expected (doc): 1 s; the value is exactly representable.
- Cause: the denominator `10^k` is a checked `u64` (`duration.rs:196`, `:203`).

### H5. Any fraction on a nanosecond unit overflows (R4) — refutes D1

- Input: `"1.0ns"`, `"0.0ns"` → `NumberOverflow`.
- Expected (doc: only values below 1 ns are unsupported): 1 ns and 0.
- Cause: `Unit::Nanosecond => return Err(Error::NumberOverflow)` (`duration.rs:276`)
  regardless of the fraction's value. Unit tests cover only non-integral cases
  (`17.5nsec`, `5.1nanos`, `0.0005ns`). Low severity.

### H6. Intermediate multiplication overflow on exact fractions (R5) — refutes D1

- Inputs: `"0.999999999min"` → `NumberOverflow` (doc value 59.999999940 s;
  `"0.99999999min"` → 59.9999994 s works); `"1.50000000000s"` (11 digits) →
  `NumberOverflow` (doc 1.5 s).
- Cause: `numerator.mul(60_000_000_000)` / `mul(1_000_000_000)` before dividing
  (`duration.rs:278–280`).

### H7. Fractions of hours and longer units must be whole seconds (R6) — refutes D1

- Inputs: `"0.0001h"` (doc 0.36 s), `"0.001d"` (86.4 s), `"1.001h"` (3603.6 s) →
  `NumberOverflow`.
- Expected (doc: `NumberOverflow` for values too large or below 1 ns precision): the
  nanosecond-exact value.
- Cause: the h/d/w/M/y fraction is computed in seconds with an exactness check
  (`duration.rs:281–285`).
- Caveat: the unit test `test_fractional_units` asserts `NumberOverflow` for
  `"0.00000005d"` (4.32 ms), so upstream may consider whole-second precision intended for
  these units. Then the finding is a documentation gap rather than a code defect. The
  contract keeps the documented semantics.

### H8. Sub-second accumulator overflow (R7) — refutes D1

- Input: `"1ns 18446744073709551615ns"` → `NumberOverflow`, although
  `"18446744073709551615ns"` alone is accepted and the sum (18 446 744 073.709551616 s)
  is representable.
- Cause: `out.subsec_nanos() + nsec` is a checked `u64` before carrying
  (`duration.rs:295`). Very low severity.

### H9. Documented sub-second limit is misstated (documentation only)

- `Error::NumberOverflow` docs: "the maximum duration written with subseconds unit is
  about 3000 years". The limit is `u64::MAX` ns ≈ 584.5 years: `"18446744073709551615ns"`
  is accepted and `"18446744073709551616ns"` overflows. (The unit test value
  `100000000000000000000ns` is about 3169 years, which may be the source of the number.)

### Informational (not findings)

- The suffix list in the `parse_duration` docs is a subset of the accepted spellings
  (`nanos`, `millis`, `secs`, `mins` and others are accepted; the `UnknownUnit` message
  says "and few variations").
- Only U+00B5 MICRO SIGN is a unit character: `"1μs"` with U+03BC GREEK SMALL LETTER MU
  gives `InvalidCharacter(1)`. Consistent with the docs, which show U+00B5.
- `" 0"` and `"0 "` are `UnknownUnit` (only the exact string `"0"` is special).
- `format_duration` output read back by `parse_duration` gives the same value on every
  probed value including `Duration::MAX`
  (`"584542046090years 7months 15days 17h 5m 3s 999ms 999us 999ns"`). The H1 panic needs
  a total of exactly 2^64 s, which no formatted `Duration` reaches.

## Timestamp parsers (`parse_rfc3339`, `parse_rfc3339_weak`, `Timestamp::from_str`)

### H10. Weak parser accepts and ignores a non-UTC offset after a fraction — refutes T3

- Input: `parse_rfc3339_weak("1970-01-01 00:00:00.5+05:30")` → `UNIX_EPOCH + 0.5 s`. Same
  with `T`, and through `"…".parse::<humantime::Timestamp>()`.
- Expected (doc: "Only UTC is supported, even if `Z` is not specified"): an error. The
  model gives `InvalidFormat`.
- Release: the time is silently taken as UTC, 5 h 30 min off.
- Cause: the fraction loop (`date.rs:169–184`) stops at a `+` six bytes from the end
  without checking the remaining bytes. Without a fraction the same offset is rejected
  (`"1970-01-01 00:00:00+05:30"` → `InvalidFormat`). Strict `parse_rfc3339` rejects this
  input because it checks `ends_with("+00:00")` first.
- Severity: silent wrong value on human input, the stated use of the weak parser.

### H11. Strict parser accepts a garbage offset after a fraction — refutes T3

- Input: `parse_rfc3339("1970-01-01T00:00:00.1+0X00Z")` → `UNIX_EPOCH + 0.1 s`.
- Expected: `InvalidFormat`.
- Cause: as H10; the strict pre-check only looks at the last byte `Z`.

### H12. Bytes after `Z` are accepted when there is no fraction — refutes T3

- Inputs: strict `"1970-01-01T00:00:00ZZZZZ"` → epoch; weak
  `"1970-01-01T00:00:00Zabcd"`, `"1970-01-01 00:00:00Zjunk"`,
  `"1970-01-01T00:00:00Z+0530"` → epoch.
- Expected: `InvalidFormat`.
- Cause: `date.rs:187` accepts any input of length 20–25 whose byte 19 is `Z`.

### H13. Empty fraction accepted — refutes T3

- Inputs: strict `"1970-01-01T00:00:00.Z"`, `"1970-01-01T00:00:00.+00:00"` → epoch; weak
  `"1970-01-01 00:00:00."` → epoch.
- Expected (RFC 3339 §5.6 `time-secfrac = "." 1*DIGIT`): rejection.

### H14. Lower-case `t` and `z` rejected — refutes T3

- Input: `parse_rfc3339("1970-01-01t00:00:00z")`, `"1970-01-01T00:00:00z"` →
  `InvalidFormat`.
- Expected (RFC 3339 §5.6 NOTE: "T" and "Z" may alternatively be lower case; the function
  is documented as parsing RFC 3339): epoch. RFC conformance gap; low severity.

### H15. `-00:00` rejected — refutes T3

- Input: `parse_rfc3339("1970-01-01T00:00:00-00:00")` → `InvalidFormat`.
- Expected (RFC 3339 §4.3: UTC time with unknown local offset): epoch. The crate docs list
  only `Z` and `+00:00`, so this is a judgment call; low severity.

## Formatter (outside the adapted function)

### H16. `Display` of `Rfc3339Timestamp` / `Timestamp` panics on unsupported times

- Inputs: `format_rfc3339(UNIX_EPOCH - Duration::from_secs(1)).to_string()` panics
  ("all times should be after the epoch", `date.rs:264`);
  `format_rfc3339(UNIX_EPOCH + Duration::from_secs(253_402_300_800)).to_string()` panics
  because `fmt` returns `Err(fmt::Error)` (`date.rs:270`) and `ToString` treats that as a
  bug. Both confirmed natively.
- Expected: documented behaviour; the docs say nothing about a range or a panic. The
  adapted contract F2 covers the `Err(fmt::Error)` decision; the pre-epoch `expect` is
  outside it.

## Judgment calls and open questions

- Q1. Leap second: `:60` is accepted at any time and mapped to `:59`
  (`"1970-01-01T00:00:60Z"` → 59 s). RFC 3339 §5.7 restricts `60` to the end of a month in
  which a leap second occurs (23:59:60 UTC); validity depends on the leap-second table,
  and the source has a TODO about it (`date.rs:131`). The contract accepts `60` anywhere, as the RFC
  grammar does.
- Q2. Years before 1970 are `OutOfRange` (`"1969-12-31T23:59:59Z"`), although `SystemTime`
  can represent them on the supported targets. Undocumented; the contract follows the
  release because the formatter cannot render such times either.
- Q3. Fraction digits after the ninth are truncated, not rounded
  (`".1234567891"` → 123 456 789 ns). Consistent with "any precision"; recorded as a
  release choice.
- Q4. `format_rfc3339` docs say "up to nine digits"; the release always writes nine when
  `nanos ≠ 0` (`"1970-01-01T00:00:00.120000000Z"`). The contract follows the instruction
  "no fraction when `nanos = 0`, else nine digits"; if "up to" was meant as "trailing zeros
  trimmed", the release would be wrong. Open.
- Q5. Error precedence among `InvalidFormat`, `InvalidDigit` and `OutOfRange`, and the
  error for inputs only the documented contract rejects (`InvalidFormat`), are fixed from
  the release; the documentation only names the kinds.
- Q6. D4's `SimpleSpans` premise is sufficient, not exact. The exact release domain is
  described by switches R3–R8 in `SpecModel.lean`.
