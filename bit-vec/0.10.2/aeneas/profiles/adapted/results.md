# Verification results — bit-vec 0.10.2, `adapted` profile

## Local replay on 2026-12-23

The offline run `adapted-c23m0qrp` on `aarch64-apple-darwin` passed the
41-root Lean audit, exact extraction and input stability checks. The six native
differential tests passed separately. The results apply to the rewritten operations
under the documented block and representation premises. They do not establish
equivalence to the release implementations.

## Previous evidence

Accepted local managed run: `.work/runs/adapted-00am9v59` (passed, 2026-12-15).
The run rebuilt `.work/adapted` from the locked release plus the recorded
add-only patches (checked against `adapted-source.json`), ran the differential
tests, regenerated `BitVecAdapted.lean` byte for byte, rebuilt the Lean package,
audited 41 theorems, re-checked the adapted tree, and found identical input
fingerprints before and after the run.

Tools: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (both unpatched), Lean 4.35.0, extraction
Rust `nightly-2026-09-17`, native Rust 1.94.1, proofs-rs
`2446bcad7d492be2d2036629e5dc94d186a23213` with the repository's reviewed
`cargo-proofs-preparation.patch` (CLI preparation only). Tool cache key
`1637c2ad41d15c83acdaf4d64c3f4fb8a03885c474879ed211026ba7eaddf7a0`.
Host and target: `aarch64-apple-darwin` (macOS). Source: crates.io bit-vec 0.10.2,
archive SHA-256 `72503af1e72be411d74ca45cd6b309878fcb35354e252fc2a3a8bda3a97082a0`.

Native differential results (separate from proof): ok. 6 passed, 0 failed. They compare every
`*_adapted` body with the unchanged release body, including panic behaviour,
on 3000 pseudo-random cases for each of `u8`, `u16`, `u32`, `u64` and `usize`, and
compare `reverse_bits_adapted` with `u8::reverse_bits` on all 256 bytes.

Proved for the adapted bodies, not the release bodies: `set` (+panic), `push`
(+overflow panic), `from_fn_general`, `truncate`, `remove_all`, `clear`, `fill`,
`set_all`, `negate`, `pop`, `none`, `any`, `eq_vec` (+length panic), `or`,
`union`, `and`, `intersect`, `difference`, `xor`, `nand`, `nor`, `xnor` (each with
the result, the "changed" flag and the length-mismatch failure), `clone_from`,
`PartialEq::eq`, `Ord::cmp`, `PartialOrd::partial_cmp`, `Blocks::next`,
`Iter::nth`, `Iter::size_hint`, `count_ones`, the derived `Iter` `Clone` (via
`clone_adapted`, a copy of the derive expansion; shown to return an identical
iterator, nothing more), `all`, `grow`, `insert`, `remove`, `append`,
`split_off`, `from_bytes_general`, and `count_zeros` / `to_bytes` with contracts
weakened by size premises (Addendum 3; about 2 EiB of storage to violate), plus
the private helper `util::reverse_bits` (table lookup replaced by a bit loop).
Failure cases are proved as `fail`, not as specific panic messages.

Not proved: `insert`'s failure at `len = usize::MAX` (excluded by its premise).
The rewrites and their correspondence argument are in
`patches/adapted-bodies.patch` (`src/adapted.rs` module doc and per-function
comments). That argument is not a formal equivalence proof.
