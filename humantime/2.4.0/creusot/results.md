# Creusot results for humantime 2.4.0

On 2026-12-23 both selections passed on `aarch64-apple-darwin`. The
[release report](proofs.toml) uses only the first row. The second row
checks an experiment with hand-written replacements for derived traits.

| Variant | Local run | Generated modules / roots | Selected modules | Closed / selected roots | Unselected modules |
| --- | --- | --- | ---: | ---: | ---: |
| Release | `run-zlt7qnih` | 73 / 118 | 62 | 107 / 107 | 11 |
| Adapted derives | `run-xvfvomj3` | 73 / 124 | 67 | 118 / 118 | 6 |

The [replay summary](evidence/replay.json) records versions, input and
result hashes, exclusions and prospective release mappings. Both fresh
runs used Creusot 0.14.0, nightly-2026-08-03, Why3 1.8.2+git, Why3find
1.3.0+dev, Z3 5.1.0 and Alt-Ergo 2.6.4, with the prover cache disabled.
The runner enumerated every module and root before selecting the
`proved` entries in [targets.json](targets.json). The selected invocation
exited successfully in each variant. All selected roots had nonempty
proof trees and valid Why3 sessions. Input and tool fingerprints matched
before and after each run. Stripping the annotated release files recovered
the pinned crate source byte for byte.

The [earlier combined summary](evidence/summary.json) and
[archive receipt](evidence/archive.json) belong to `run-yryz9lpj` on
2026-12-15. That run used earlier sources and scripts, including a
runner that was subsequently truncated. Its full prover runs returned
nonzero because of known open targets. The new runner keeps these targets
visible in the inventory and excludes them from the successful selections.
An open label below refers to the known blocker, without a fresh attempt
on the excluded target. Closure of a trait refinement alone gives no proof
of its implementation, and generated type-invariant goals give no
functional contract for a derived trait.

## Public scope

The release replay checks the 17 release body contracts listed in
[the local claim inventory](publication/claims.json). A diagnostic using
the cargo-proofs 0.5.0 source scanner matched 13 public declarations to
the fresh body modules by file and source span. Each has precondition
`true`. Two reverse `From` implementations have standard-library receivers,
and the two `Deref` implementations use `check(ghost)`. The scanner omitted
those four. No registration or publication is implied. The other ten
entries in the local inventory concern adapted derives only.

## Additional checked properties and limits

* The lemmas `fmt_parts_decomposes` and `fmt_parts_unique` prove the
  decomposition and uniqueness conditions of [specification §2](specification.md)
  for the transcribed formulas, including the bounds of 11 months and
  30 days. Source review connects those formulas to the nonzero formatting
  branch. The `Display` body remains excluded. Neither the emitted text nor
  the absence of formatting panics was verified.
* The existing conditional contract on `add_current` excludes the case
  where exactly one second of nanoseconds carries into `u64::MAX` seconds.
  This is a deviation from the requested unconditional C-D-safe contract.
  The new lemma `h1_reaches_add_current_panic` checks that the concrete
  arithmetic state for [HUMANTIME-001](../verification/findings/HUMANTIME-001.md)
  violates that precondition. The lemma alone establishes neither reachability
  through the parser nor a runtime panic. In a separate diagnostic using
  [the precondition-removal script](scripts/unconditional_add_current.py),
  Why3find closed 27 of 28 subgoals. The remaining obligation was the
  precondition of `Duration::new`. The native witness refutes the unconditional
  claim. No unconditional safety guarantee follows from the selected proof.
* The adapted `DurationError::eq` comparison of the `unit` string relies on
  the identification of its deep model with its character view, as explained
  in [assumptions.md](assumptions.md).

## Native comparison

Rust 1.94.1 passed 7,635 adapted-derive comparisons in each of the debug
and optimized builds. The comparisons are separate evidence for the adapted
experiment and do not establish semantic equivalence to the release.

## Per-method status

Two variants (see [correspondence.md](correspondence.md)):

- **release**: annotation-only copy; the bodies are byte-identical to the release.
- **adapted**: generated adapted-derive variant. Hand-written impls replace the listed
  derives. Correspondence to the release derives is a native differential test, not a
  proof.

| Item | Status | Contract checked |
| --- | --- | --- |
| `humantime::Duration::new` | **proved (release)** | `result.0 == value`, `result@ = value@`; no panic |
| `Duration: AsRef::as_ref`, `Deref::deref` | **proved (release)** | `*result == self.0`; `deref` also `check(ghost)` |
| `From<std Duration> for Duration`, `From<Duration> for std Duration` | **proved (release)** | identity on the field, `@` preserved |
| `Timestamp: AsRef::as_ref`, `Deref::deref`, `From<SystemTime>`, `From<Timestamp> for SystemTime` | **proved (release bodies)** | `*result == self.0` / identity on the field. Verified against the Creusot-only `Timestamp` stand-in with the same field ([correspondence](correspondence.md)) |
| `format_rfc3339`, `_seconds`, `_millis`, `_micros`, `_nanos` | **proved (release)** | `result.0 == t` and `result.1` is `Smart`/`Seconds`/`Millis`/`Micros`/`Nanos`; no precondition |
| `Rfc3339Timestamp::get_ref` | **proved (release)** | `*result == self.0` |
| `format_duration` | **proved (release)** | `result.0 == d` |
| `FormattedDuration::get_ref` | **proved (release)** | `*result == self.0` |
| private `is_leap_year` | **proved (release)** | Gregorian rule on `y@` |
| private `two_digits`, `two_digits_inner` | **proved (release)** | `Ok(10·d1 + d2)` iff both bytes are ASCII digits, otherwise `Err(InvalidDigit)` / `None` (uses the trusted `to_digit` model) |
| private `OverflowOp::mul`, `OverflowOp::add` for `u64` | **proved (release)** | exact product/sum or `Err(NumberOverflow)` exactly on overflow |
| private `add_current` | **proved (release), conditional** | Under the precondition `¬(out@ % 10^9 + nsec@ = 10^9 ∧ out@/10^9 + sec@ = u64::MAX)`: no panic; `Ok` ⇒ `out'@ = out@ + sec@·10^9 + nsec@`; `Err(NumberOverflow)` leaves `out` unchanged and arises only from a `u64` overflow stage. The excluded case is the panic condition of `Duration::new` here. It is reachable from `parse_duration` (`"18446744073709551615s 1000ms"`), which is [HUMANTIME-001](../verification/findings/HUMANTIME-001.md). Unconditional no-panic (spec C-D-safe) is therefore **refuted** by the native witness, not by a Creusot goal |
| private `OverflowOp::div` | **open** | `self % other` panics for `other = 0`; the private generic trait gives no place for a nonzero-divisor precondition, and its caller `parse_unit` is not translated |
| `DurationError: PartialEq::eq` | **proved (adapted)**; release: blocked | Same variant and all fields equal (`unit` by `String` deep model = view), and the trait refinement. Release derive: the body uses `discriminant_value` (translated as `assert false`), and the refinement fails without a contract |
| `DurationError: Clone::clone` | **proved (adapted)**; release: no contract | same variant and fields, `unit@` preserved (trusted `String::clone` model). The release derive's goals close only for type invariants, with no semantic claim |
| `humantime::Duration: Clone`, `PartialEq`, `PartialOrd`, `Ord`, `Default` | **proved (adapted)**; release: refinement open | `result == *self`; `result = (self@ = other@)`; `partial_cmp`/`cmp` = integer order on `@`; `default()@ = 0` (trusted `Duration::default` model) |
| `FormattedDuration: Clone`, `Rfc3339Timestamp: Clone`, `Timestamp: Clone` | **proved (adapted)** | field-wise identity (trusted std `Duration`/`SystemTime` `Clone` models) |
| `Timestamp: PartialEq`, `Eq`, `PartialOrd`, `Ord` | **blocked** | creusot-std has no `DeepModel` for `SystemTime`, and the orphan rule forbids adding one. These impls cannot be compiled by Creusot 0.14 |
| `TimestampError: PartialEq`, `Clone` | not claimed here; proved by Aeneas (default profile) | the Creusot derived `eq` body has the same `discriminant_value` blocker |
| `parse_duration`, `Duration::from_str` | **blocked (tool)** | `Chars::next` needs `IteratorSpec for Chars` (orphan rule); `Unit::from_str`'s `&str` literal match: "Unsupported constant expression"; no `as_str`/slicing/`is_whitespace` models. Covered by the Aeneas adapted profile |
| `parse_rfc3339`, `parse_rfc3339_weak`, `Timestamp::from_str` | **blocked (tool)** | the byte-string literal comparison `&b[19..] != b"+00:00"` crashes Creusot (`term.rs:567`, `lower_literal` todo); string-literal lengths have no view. Covered by the Aeneas adapted profile |
| all `Display` impls, all `Debug` impls | **excluded** | `fmt::Formatter` output is not modelled. `Rfc3339Timestamp`/`Timestamp` `Display` are also hit by the byte-literal crash. Derived `Debug` goals close with no claim |
| `std::error::Error` impls | **excluded** | no methods; `dyn Error` |
| `humantime::Duration: Hash` | **excluded** (open goal) | the derived body calls the contract-less `<std::time::Duration as Hash>::hash` |

## Release parsers and formatters: tool blockers

The minimized diagnostics are in [probe-evidence/](probe-evidence/README.md). The spec's
priority targets C-T-safe, T1, T2, C-D-safe (beyond `add_current`), C-D-err, C-D-zero,
D3, D4 and T4 all need the bodies of `parse_rfc3339_weak`/`parse_duration`, which the
pinned Creusot cannot translate unchanged. The lead's decision was not to write Creusot
rewrites of the parsers. The Aeneas adapted profile covers them.
