# humantime 2.4.0 public API inventory (all tools)

Every public item re-exported from `lib.rs` (default features; `mu` changes only the
`format_duration` text). Tools: **Aeneas** (this repository's `aeneas/profiles/{default,adapted}`)
and **Creusot** (`../../../creusot/`, run `run-yryz9lpj`, see [its results](../../../creusot/results.md)).

Status meanings:
- **proved (release)** — theorem/contract on the unchanged release body (Aeneas `default`; Creusot
  release variant, an annotation-only copy whose stripped bytes equal the release).
- **proved (adapted)** — on an add-only rewrite (Aeneas `adapted`: byte-slice bodies) or on the
  Creusot `adapted-derive` variant (hand-written impls matching the derive expansion). Release
  correspondence rests on review and native differential tests, not proof.
- **refuted** — a checked theorem shows the documented contract false for the adapted code on a
  concrete input; the native finding reproduces it on the release. **native-only** — reproduced
  natively without a formal refutation.
- **excluded** — outside what the tools can express (reason given). **blocked** — expressible in
  principle, but the pinned tool fails (reason given). **unproved** — no theorem.

| Public method | Tool | Status | Evidence / reason |
| --- | --- | --- | --- |
| `parse_duration` | Aeneas (adapted) | proved: behaviour record (D5) for all valid UTF-8; soundness against the documented model (D3, input without whitespace inside numbers); refuted: D1, D2 (panic) | `parse_duration_out`, `parse_duration_sound`, `d2_refuted_H1`, `d1_refuted_H1/H2`; HUMANTIME-001/-005; -006/-007 native-only; D4 `parse_duration_complete_simple` returns the exact documented value on valid UTF-8 with `SimpleSpans`, no whitespace inside numbers and a successful documented parse. `ne_offset_doc` concerns only the documented model |
| `parse_duration` (release body) | Creusot | blocked | `Chars::next` has no `IteratorSpec` (orphan rule), `&str` literal `match` unsupported in `Unit::from_str`; helper `add_current` proved with the exact panic precondition, `OverflowOp::mul/add` proved |
| `parse_rfc3339` | Aeneas (adapted) | proved: behaviour record (T4), completeness on canonical timestamps (T1), out-of-range rejection (T2); refuted: documented contract T3 | `parse_strict_obs`, `parse_strict_complete`, `strict_out_of_range`, `refute_strict_*`; HUMANTIME-002/003/004/010 |
| `parse_rfc3339_weak` | Aeneas (adapted) | proved T4, T1, T2; refuted T3 | `parse_weak_obs`, `parse_weak_complete`, `weak_out_of_range`, `refute_weak_*`; HUMANTIME-002/003 |
| `parse_rfc3339`, `parse_rfc3339_weak` (release bodies) | Creusot | blocked | byte-string literal comparison crashes Creusot 0.14.0 (`term.rs:567`, minimized `b == b"+0"`); `two_digits`/`is_leap_year` helpers proved |
| `Rfc3339Timestamp: Display` | Aeneas (adapted) | proved (arithmetic body) / excluded (output) | `format_ok` (F1), `format_none` (F2): civil-date computation and digits equal the spec's `render`; `fmt::Formatter` output and `duration_since` excluded; HUMANTIME-008 native |
| `format_rfc3339`, `_seconds`, `_millis`, `_micros`, `_nanos` | Creusot | proved (release) | store the time and the named precision for every `SystemTime` |
| `Rfc3339Timestamp::get_ref` | Creusot | proved (release) | returns the stored time |
| `Rfc3339Timestamp: Clone` | Creusot | proved (adapted-derive) | trusted `Clone` for `SystemTime` |
| `Rfc3339Timestamp: Debug` | — | excluded | `fmt::Formatter` output |
| `format_duration`, `FormattedDuration::get_ref` | Creusot | proved (release) | store / return the duration |
| `FormattedDuration: Clone` | Creusot | proved (adapted-derive) | |
| `FormattedDuration: Display` | — | excluded (output); not attempted (no-panic, decomposition) | `fmt::Formatter` output; Creusot spec §2 no-panic and `fmt_parts` lemma not attempted (body `no_translate`); round trip covered only by native tests; spec obligation `format_duration_roundtrip` open |
| `FormattedDuration: Debug` | — | excluded | `fmt::Formatter` output |
| `DurationError: PartialEq::eq`, `Clone::clone` | Creusot | proved (adapted-derive) | release derives carry no contract (trait-refinement goals open); trusted `String::clone` |
| `DurationError: Display`, `Debug`, `std::error::Error` | — | excluded | `fmt::Formatter`; `dyn Error` |
| `TimestampError: PartialEq::eq`, `Clone::clone` | Aeneas (default) | proved (release) | `timestampErrorEq`, `timestampErrorClone`; `Copy` is a marker |
| `TimestampError: Display`, `Debug`, `std::error::Error` | — | excluded | `fmt::Formatter`; `dyn Error` |
| `humantime::Duration::new`, `AsRef::as_ref`, `Deref::deref`, `From<std Duration>`, `From<humantime::Duration> for std Duration` | Creusot | proved (release) | identity on the wrapped value (Aeneas blocked: `Nanoseconds` pattern type) |
| `humantime::Duration: Clone`, `PartialEq`, `PartialOrd`, `Ord`, `Default` | Creusot | proved (adapted-derive) | `Copy`, `Eq` are markers; trusted `Default` = zero |
| `humantime::Duration: Hash` | — | excluded | hasher state not modelled; std `Duration::hash` has no contract |
| `humantime::Duration: FromStr` | Aeneas (adapted) | proved (D6: equals `parse_duration`) and refuted via D1/D2 | `duration_from_str_eq`; Creusot release body blocked with `parse_duration` |
| `humantime::Duration: Display`, `Debug` | — | excluded | `fmt::Formatter` |
| `Timestamp: AsRef`, `Deref`, `From<SystemTime>`, `From<Timestamp> for SystemTime` | Creusot | proved (release, against a same-field declaration without derives) | see Creusot correspondence |
| `Timestamp: Clone` | Creusot | proved (adapted-derive) | trusted `Clone` for `SystemTime`; `Copy`, `Eq` are markers |
| `Timestamp: PartialEq`, `PartialOrd`, `Ord` | Creusot | blocked | creusot-std has no `DeepModel` for `SystemTime` (orphan rule) |
| `Timestamp: Hash` | — | excluded | hasher state not modelled |
| `Timestamp: FromStr` | Aeneas (adapted) | proved (T5: equals the weak parser, so T4/T1/T2 hold) and refuted via T3 | `timestamp_from_str_eq`, `timestamp_from_str_obs` |
| `Timestamp: Display` | Aeneas (adapted) | proved (arithmetic body) / excluded (output) | delegates to `format_rfc3339(..).fmt`: body as for `Rfc3339Timestamp: Display` |
| `Timestamp: Debug` | — | excluded | `fmt::Formatter` output |

Private helpers proved: `date::is_leap_year` (Aeneas release `HumantimeDefaultProofs.isLeapYear`;
Creusot release), `two_digits` (Creusot release), `OverflowOp::mul/add` (Creusot release), and `add_current` proved only under an added
precondition (a declared deviation from the Creusot specification); its unconditional no-panic
contract is refuted natively (HUMANTIME-001) and on the Aeneas adapted parser (`d2_refuted_H1`). Open: `OverflowOp::div` (division by zero; no place for
a precondition on the private trait), derived enum `eq` bodies under Creusot (`discriminant_value`
translates to `assert false`).
