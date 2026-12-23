# Verification results — default profile (release bodies)

## Local replay on 2026-12-23

The isolated offline run `default-r64ntw_j` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 4 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-r64ntw_j/result.json`
(SHA-256 `241f440e344c41cba1a31ce6db2c0f6be081f40cca512aaf761388e4391b4726`).

## Earlier evidence

Accepted local run: `.work/runs/default-ss6bw10y` (2026-12-15, round 3; earlier passing runs `default-1v985hek`, `default-uge47cve`, `default-xobi28d6`, `default-3vscrwcl` had the same default-profile proofs and differed only in documentation/report prose; aarch64-apple-darwin macOS,
`bash scripts/verify.sh --offline`), status `passed`.

- Inputs: glob 0.3.4 crates.io archive `e4eba85ea1d0a966a983acd07deee566e67395d2d96b6fb39e62b5a833f1eb0b` restored to `.work/source`
  (source.lock.json), tool lock [toolchain.lock.json](toolchain.lock.json) (Aeneas
  `be86ab0f`, Charon `08d7c9d5`, Lean 4.35.0, extraction Rust nightly-2026-09-17, native
  Rust 1.94.1, proofs-rs `2446bcad` + CLI preparation patch). Input fingerprints identical
  before and after the run.
- Extraction: `scripts/check-extraction.py default` regenerated `Glob.lean` byte for byte
  (no axioms/opaque/sorry); unchanged release bodies of `MatchOptions::new`, derived
  `Clone`/`PartialEq`/`Default` on `MatchOptions`, and the private `parse_char_specifiers`.
- Lean: clean `lake build`; audit of 4 theorems (only `propext`, `Classical.choice`,
  `Quot.sound`).
- Mapped claims (4): `MatchOptions::new`, `Default::default`, `Clone::clone`,
  `PartialEq::eq` — see [specification.md](specification.md).
- Native (separate evidence): `cargo test --locked --offline` — 17 unit tests, 1 integration test, 7 doctests (5 passed, 2 ignored) passed.

Not covered here: everything else; see the
[coverage ledger](../adapted/api-inventory.md).
