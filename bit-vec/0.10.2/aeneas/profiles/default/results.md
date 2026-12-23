# Verification results — bit-vec 0.10.2, `default` profile

## Local replay on 2026-12-23

The isolated offline run `default-amcwgrk6` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 15 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-amcwgrk6/result.json`
(SHA-256 `7e7c567f5029978a3dffdf700db3f27e037217a42cd09214717703e4a75ff141`).

## Earlier evidence

Accepted local managed run: `.work/runs/default-dj8eu86t` (passed, 2026-12-15).
The run regenerated `BitVecRs.lean` byte for byte from the unchanged release
(default features), ran the native tests, cleaned and rebuilt the Lean package,
audited 15 theorems (only `propext`, `Classical.choice`, `Quot.sound`
allowed), and found identical input fingerprints before and after the run.

Tools: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (both unpatched), Lean 4.35.0, extraction
Rust `nightly-2026-09-17`, native Rust 1.94.1, proofs-rs
`2446bcad7d492be2d2036629e5dc94d186a23213` with the repository's reviewed
`cargo-proofs-preparation.patch` (CLI preparation only). Tool cache key
`1637c2ad41d15c83acdaf4d64c3f4fb8a03885c474879ed211026ba7eaddf7a0`.
Host and target: `aarch64-apple-darwin` (macOS). Source: crates.io bit-vec 0.10.2,
archive SHA-256 `72503af1e72be411d74ca45cd6b309878fcb35354e252fc2a3a8bda3a97082a0`.

Native results (separate from proof): ok. 61 passed, 0 failed; ok. 47 passed, 0 failed; ok. 64 passed, 0 failed; ok. 47 passed, 0 failed; ok. 2 passed, 0 failed. The two-test line is the finding
reproducer (`verification/native`), which passes because it asserts the faulty
behaviour of BITVEC-001.

Proved on unchanged release bodies (14 API theorems in `Proofs.Api`, see
[`theorems.json`](theorems.json) and [`proofs.toml`](proofs.toml)): `new_general`,
`Default::default`, `with_capacity_general` (contents only), `from_elem_general`,
`blocks`, `storage`, `get`, `len`, `is_empty`, `Index::index` (with panic),
`Clone::clone`, `IntoIterator::into_iter` (with end-to-end drain),
`IntoIter::next`, `IntoIter::next_back`. In addition, `lawfulBlock_satisfiable`
shows that the `LawfulBlock` premise is consistent.

Every theorem assumes the trusted `LawfulBlock` premise on `B: BitBlock`; most also assume `Valid` inputs.
`set`, `push` and `from_fn_general` were proved on the release bodies (`Proofs.Set`,
`Proofs.Push`, `Proofs.FromFn`), but those proofs transitively use the Aeneas
library axiom `core.fmt.Formatter`, reached through `set`'s formatted panic
message. They are therefore not in the audited inventory. Message-free copies are
proved in the `adapted` profile. `get_unchecked` depends on the library axiom
for `slice::get_unchecked` and is unproved. See the
[API inventory](api-inventory.md) for every public API.
