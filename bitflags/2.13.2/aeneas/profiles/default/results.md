# Verification results

The managed profile checks 64 Lean theorems. The 60 callable mappings comprise 19 concrete inherent operations, nine operator and assignment entry points, eight concrete backing-type operations, three generic `Flag` constructor/accessor contracts, and 21 conditional generic `Flags` defaults. The other four theorems are facts about the example's constants. The [coverage ledger](coverage.md) identifies the open obligations.

The profile regenerated both models byte-for-byte, built the local Lean modules and independently audited each named theorem. The only permitted transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. Before and after input fingerprints match. See the [summary](evidence/summary.json) and [archive descriptor](evidence/archive.json).

Native testing ran separately. The release passed 54 unit tests and 20 doctests, with one ignored doctest. The module-alias adaptation passed 54 unit tests. The [native findings](../../../verification/findings/README.md) document the signed hexadecimal roundtrip failure, the empty-name lookup discrepancy and the macro scrutinee evaluation question.

## Inputs

The source is the latest non-yanked release observed in the official crates.io sparse index on 2026-11-30. The archive SHA-256 is `3ded4057c258ba199e2d26386d3af3780957ecaee6c4ef4041c6b4b8b97c0b06` and the archive identifies VCS commit `80ce9b545acb0bd42150695fc351889cac1d8eb4`. The crates.io version API returned HTTP 403 during capture. The source lock was established with the archive and its checksum from the official sparse index.

The target is `aarch64-apple-darwin` with the Cargo feature `example_generated`. The independent workspace preserves the release's selected feature and dependency surface. Cargo records the inherited unused `creusot-std` patch in the lockfile and verification checks the Cargo configuration identities before and after. The outer locked workspace also resolves under an external Cargo working directory.

The [tool lock](toolchain.lock.json) pins unmodified Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a` and Charon `08d7c9d50144bd84848212c24701253585e90d1f`, extraction Rust `nightly-2026-09-17`, native Rust `1.94.1` and Lean `4.35.0`. The verification wrapper selects the pinned rustc sysroot explicitly. The release model uses archived source bytes. The generic model uses the [module alias patch](generic-source.patch), with exact replay checks before extraction and after the Lean audit.

## Recorder preflight

The full local report includes the three findings. The pinned proofs-rs CLI rejects the `report.findings` field. A preflight projection omitted only the unsupported findings and retained all 60 ordered API, module, theorem and precondition mappings. It reached the CLI's commit-and-push prerequisite. Separately, the actual adapter's callable scanner ran with the example feature selected and failed with `Cyclic or excessively nested import aliases` before resolving any mapped callable. These are recorder limitations. The managed local theorem audit and native tests are separate evidence.

The archive includes the formal run, the source capture, extraction trial inputs and diagnostics, native reproduction evidence and the recorder preflight. It is retained locally and its hashes do not provide a download location.
