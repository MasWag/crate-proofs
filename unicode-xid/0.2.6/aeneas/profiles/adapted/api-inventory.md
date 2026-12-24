# unicode-xid 0.2.6 public API inventory

The specification agent derived this inventory on 2026-12-14 from the release source in
`.work/source`. It read `src/lib.rs` and `Cargo.toml` in full. From `src/tables.rs` it read
only the public declarations. The inventory lists every public item under all features.

A contract column says what must be proved. It does not mean the item is proved. The
prover fills in the Status column. The reviewer checks it.

| Item | Kind | Intended contract | Status |
| --- | --- | --- | --- |
| `unicode_xid::UnicodeXID` | Trait declaration with no default bodies. `char` is the only implementer. | None. It has no behaviour of its own. Its methods are covered by the two rows below. | Not separately claimed: declaration only (no bodies); covered through its sole implementation below. |
| `<char as UnicodeXID>::is_xid_start` | Method, `char -> bool` | A1 on `adapted.is_xid_start_u32`, with the char boundary and the adaptation correspondence ([specification](specification.md#contracts)) | Proved on the adapted transcription and the [scalar-normalized release model](../scalar/specification.md) (`UnicodeRelease.startChar`). The latter uses unchanged Rust, LLBC normalization and the standard-library search observation model. No raw release mapping. |
| `<char as UnicodeXID>::is_xid_continue` | Method, `char -> bool` | A2 on `adapted.is_xid_continue_u32`, with the char boundary and the adaptation correspondence ([specification](specification.md#contracts)) | Proved on the adapted transcription and the [scalar-normalized release model](../scalar/specification.md) (`UnicodeRelease.continueChar`). The latter uses unchanged Rust, LLBC normalization and the standard-library search observation model. No raw release mapping. |
| `unicode_xid::UNICODE_VERSION` | Constant `(u64, u64, u64)`, re-exported from `tables` | D1, which requires the value `(16, 0, 0)` ([default specification](../default/specification.md)) | **Proved (unchanged release model)**: `unicode_xid.proofs.unicode_version_spec` (D1, default profile). Not recordable on proofs.rs (the CLI discovers callables only). |
| feature `no_std` | Cargo feature | None. It changes no code in 0.2.6, because the crate is unconditionally `#![no_std]`. | Excluded (no code effect: the crate is unconditionally `#![no_std]`). Documentation mismatch recorded as finding UNICODE-XID-001 (upstream issue #30). |
| feature `bench` | Cargo feature, nightly only | Excluded. It enables `feature(test, unicode_internals)` and `extern crate test`, and adds no API. | Excluded (nightly-only benchmark support, no API). Natively, `cargo +nightly-2026-09-17 test --lib --features bench` builds and passes 8 tests (log: `.work/probes/bench-feature-test.log`, local only). |

`tables::derived_property::XID_Start` and `XID_Continue` are `pub` inside the private module
`tables`, so they cannot be reached from outside the crate. They are listed under no row.
Code under `cfg(test)` and the benchmarks are not public and are not listed.

## Scalar profile

[Audit and census](../scalar/results.md) cover both methods.
`preserve_comparisons` checks the embedding for the four comparisons in the
extracted bodies. `tableStart` and `tableContinue` check the unchanged flat
tables against the reference. `compare_eq`, `domain` and `lookup` prove that
the standard-library observation contract applies and gives the expected
membership test. `agreeStart` and `agreeContinue` establish agreement with
the numeric transcription under these [boundaries](../scalar/specification.md).

## Earlier adapted profile obligations

| Obligation | Status | Evidence |
| --- | --- | --- |
| Table correctness: transcribed tables = Unicode 16.0.0 ranges | Proved on the transcription | `xid_start_table_eq`, `xid_continue_table_eq` (kernel computation through `adapted.entry`); release tables converted by `scripts/derive-adapted.py` (checked line format and counts) |
| Search correctness: transcribed `binary_search_by(..).is_ok()` | Proved on the transcription | `bsearch_range_table_spec`, `binary_search_range_loop_spec` (termination, bounds, hit iff some interval contains `c`) |
| ASCII fast path | Proved | `ascii_xidStart`, `ascii_xidContinue`; used in A1/A2 |
| Whole classifier, every `u32` | Proved on the transcription | A1 `is_xid_start_u32_spec`, A2 `is_xid_continue_u32_spec` |
| `char` -> `u32` boundary (`ch as u32` = scalar value, `char` order = scalar order) | Trusted (Rust language definition); native census only | `verification/native` census, 1,112,064 chars, 0 mismatches |
| Release correspondence (transcription equivalent to the release `char` bodies, incl. std `binary_search_by`) | Not formally established; source review + native census | `adapted.rs.in` header; census compares release methods (compiled from `.work/adapted`, i.e. release + appended module) with the transcription |
| `UNICODE_VERSION` | Proved on the unchanged release | `unicode_version_spec` (default profile) |

Remaining work: formal release equivalence requires tool support for `char` ordering/casts
and a `binary_search_by` model (not available in unmodified Aeneas `be86ab0f`).

## Per-method status by tool (round 2, 2026-12-15)

| Public item | Aeneas | Creusot | Overall |
| --- | --- | --- | --- |
| `<char as UnicodeXID>::is_xid_start` | Proved on the adapted numeric transcription (A1); release body not translatable (char ordering, `char as u32`, non-ASCII `char` literals, `binary_search_by`) | Proved on the **release body** (annotations only, plus `static`->`const` for the tables): terminates and returns `ucd_xid_start(self@)` for every `char`, under the trusted `binary_search_by` contract (`creusot/src/std_model.rs`); see `creusot/results.md` | Proved (Creusot, release body) |
| `<char as UnicodeXID>::is_xid_continue` | Same (A2) | Same, `ucd_xid_continue(self@)` | Proved (Creusot, release body) |
| `UNICODE_VERSION` | Proved on the unchanged release (D1, default profile) | Not restated (optional per spec) | Proved (Aeneas, release) |
| trait `UnicodeXID` | Declaration only | The trait declares no contract; the contracts are on its only impl (`char`) | Covered via its impl |
| feature `no_std` | Excluded: no code effect (finding UNICODE-XID-001) | — | Excluded (reason recorded) |
| feature `bench` | Excluded: nightly-only benchmark support, no API | — | Excluded (reason recorded) |

No public method remains unproved; none is refuted.
