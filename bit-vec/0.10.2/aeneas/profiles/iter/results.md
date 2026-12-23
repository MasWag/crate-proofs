# Verification results — bit-vec 0.10.2, `iter` profile

The 2026-12-23 offline replay in an isolated checkout passed under
`.work/runs/iter-bzyqdykj`. The earlier 2026-12-15 receipt is
`.work/runs/iter-ckl97dpm`. Both cover the same five audited theorems.
The iterator contracts assume a lawful bit block and a valid vector.
The next and next-back steps also require the range end to be within the vector.
The run regenerated `BitVecIter.lean` byte for byte from the unchanged release,
ran the crate's native tests, rebuilt the Lean package, audited 5 theorems,
and found identical input fingerprints before and after the run.

Tools: Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon
`08d7c9d50144bd84848212c24701253585e90d1f` (both unpatched), Lean 4.35.0, extraction
Rust `nightly-2026-09-17`, native Rust 1.94.1, proofs-rs
`2446bcad7d492be2d2036629e5dc94d186a23213` with the repository's reviewed
`cargo-proofs-preparation.patch` (CLI preparation only). Tool cache key
`1637c2ad41d15c83acdaf4d64c3f4fb8a03885c474879ed211026ba7eaddf7a0`.
Host and target: `aarch64-apple-darwin` (macOS). Source: crates.io bit-vec 0.10.2,
archive SHA-256 `72503af1e72be411d74ca45cd6b309878fcb35354e252fc2a3a8bda3a97082a0`.

Native results (separate from proof): ok. 61 passed, 0 failed; ok. 47 passed, 0 failed.

Proved on unchanged release bodies: `BitVec::iter` (with end-to-end drain),
`Iter::next`, `Iter::next_back`. `get` and `len` are restated here as helpers
because this package has its own copy of the generated types. The profile exists
because Charon translates the whole `Iterator for Iter` impl, with axioms for its
`nth`/`size_hint` overrides, when `Iter::next` is selected together with the
default-profile entries.
