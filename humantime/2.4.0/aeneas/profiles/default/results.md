# Verification results — default profile

The 2026-12-23 isolated run `default-psqbgb1z` passed all three default-profile
theorem checks, extraction and input stability checks. The native tests passed
separately. The two release mappings remain limited to the selected traits.

Earlier accepted local managed run: `default-xasofslv` (2026-12-15, aarch64-apple-darwin, macOS; result.json SHA-256 `0c6bc17b…`),
status **passed**. The run regenerated `Generated/aarch64-apple-darwin/Humantime.lean` from
the unchanged release bodies byte for byte, cleaned and rebuilt the Lean package, audited
the three theorems below and their transitive axioms (only `propext`, `Classical.choice`,
`Quot.sound`), ran the native tests, and found identical input fingerprints before and
after. Full logs stay in the ignored `.work/runs/default-xasofslv`. Earlier passing runs `default-uk1mmdp6` and `default-3qq9lanv` predate later edits elsewhere in the tree.

| Theorem | Release item | Statement | Scope |
| --- | --- | --- | --- |
| `HumantimeDefaultProofs.timestampErrorEq` | `TimestampError: PartialEq::eq` | for all `a b`, returns `true` iff `a = b` | public claim |
| `HumantimeDefaultProofs.timestampErrorClone` | `TimestampError: Clone::clone` | for all `a`, returns `a` | public claim |
| `HumantimeDefaultProofs.isLeapYear` | private `date::is_leap_year` | for every `u64`, returns the Gregorian rule | helper, not a claim |

Each is a total-success contract (the function returns `ok`), so it excludes panics.

Native observations (separate from proof): `cargo test --locked --offline` and with
`--all-features` (feature `mu`) both passed — 38 unit tests and 5 doctests each — with
Rust 1.94.1.

Every other public API is listed with its status and reason in the
[API inventory](../adapted/api-inventory.md). Release-body extraction is blocked for
the parsers and formatters by `Chars::next`, `str` patterns, `char::to_digit`, opaque
`SystemTime`, the pattern-typed `Nanoseconds` field of `std::time::Duration` (rejected by
Aeneas as `TPattern`), and `fmt::Formatter`; `DurationError`'s derives need `String`
`eq`/`clone`, which exist only as opaque axioms.

Tools: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (unpatched), Lean 4.35.0, extraction Rust
`nightly-2026-09-17`, native Rust 1.94.1, proofs-rs `2446bcad7d492be2d2036629e5dc94d186a23213`
with the recorded CLI preparation patch (tool store `1637c2ad…`).
