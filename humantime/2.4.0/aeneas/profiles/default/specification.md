# humantime 2.4.0 default-profile contracts

The default profile extracts release bodies unchanged from `.work/source/src`, default
features, 64-bit target. Only the items below extract; every other public item is covered,
or excluded with a reason, by the [adapted specification](../adapted/specification.md),
whose API table lists every public item. The model functions named here are in
[../adapted/spec-draft/SpecModel.lean](../adapted/spec-draft/SpecModel.lean).

Contracts are total success: for every input of the stated type the function returns
`ok` with the stated value. No premise is needed for any of them.

## 1. `date::is_leap_year(y: u64) -> bool` (private helper, `date.rs:199`)

For every `y : u64`: `is_leap_year y = ok (isLeap y.val)`, where
`isLeap y = (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0` (proleptic Gregorian rule).
This includes `y = 0` and `y = u64::MAX`; only `%` is used, so no machine operation can
fail. Sanity values: 1900 false, 2000 true, 2023 false, 2024 true, 2100 false.

The helper is private; the theorem supports the adapted timestamp parser (target T in
the adapted specification), which calls it unchanged. It does not by itself establish any
public API.

## 2. `<date::Error as PartialEq>::eq` (public as `TimestampError`)

`date::Error` is a field-less enum `OutOfRange | InvalidDigit | InvalidFormat` (model
`TErr`). For all `a b`: `eq a b = ok (decide (a = b))`, i.e. `true` exactly when both are
the same variant. `ne` is the default method and is not separately targeted.

## 3. `<date::Error as Clone>::clone` (public as `TimestampError`)

For every `a`: `clone a = ok a`.

## Not in this profile

- `Copy` for `date::Error` is a marker and has no body.
- `Debug`, `Display` and `std::error::Error` for `date::Error` go through
  `fmt::Formatter` or default methods: excluded (classes fmt and dyn of the adapted API
  table).
- `duration::Error` derives `PartialEq` and `Clone` over a `String` field; they are not
  targeted here. Its adapted mirror `ErrorAdapted` is used only as a result type.
- Every parser and formatter body uses `str`, `Chars`, `std::time` or `fmt::Formatter`
  and is specified in the adapted profile.

## Trusted models

None beyond Aeneas's own semantics of `u64` remainder and comparison.
