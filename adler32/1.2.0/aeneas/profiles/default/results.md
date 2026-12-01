# Managed proof results

The local managed run `default-tqktabbt` passed on 2026-12-01 for
`aarch64-apple-darwin`. It verified the unchanged adler32 1.2.0 release
with Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`,
Charon `08d7c9d50144bd84848212c24701253585e90d1f`, Lean 4.35.0,
extraction Rust nightly-2026-09-17 and native Rust 1.94.1. Aeneas and
Charon match their pinned source trees. The tool lock records the separate
proofs-rs preparation patch.

- Both default features and `--no-default-features` regenerated the maintained
  Lean model byte-for-byte, SHA-256
  `b164049b53e3737d53facd3f6488ac7fbfa82d597ce6f53202d18dd556d247d3`.
- A clean local Lake build and theorem audit passed for 27 named theorems,
  including the ten API mappings. The axiom allowlist contains `propext`,
  `Classical.choice` and `Quot.sound`.
- The before and after input fingerprints matched, SHA-256
  `c5a19ba15772f738aa5d5d695f2bb9fb2a841c5885f02c252d3c25dd652c4f5a`.
  The separate Cargo context records also matched. Workspace and isolated
  working directories resolved equal Cargo metadata despite the inherited
  unused Creusot patch.
- Native checks separately passed four release tests, the no-default-feature
  library build check, 55 seed and buffer-length comparisons, five rolling
  controls, six reader fragment schedules, and two reader error cases. The
  controls also asserted both the actual and expected values for the reported
  rolling discrepancy.

The kernel checked the whole-buffer fold, all update branches, the wrapping
semantics of removal, and the bounded rolling law. The end-to-end counterexample
checks the generated `from_buffer → remove → hash` composition. Removing
the oldest byte from the 66,033-byte example yields `0x02e00001`, with
`0x01ff0001` as the checksum of the remaining zeros. The separate
[native finding](../../../verification/findings/ADLER32-001.md) includes
a minimal Rust reproducer.

The generic `adler32<R: Read>` API remains outside the formal coverage.
The [reader probe record](../../../verification/reader-boundary.md) describes
the I/O dependency and rejected raw buffer operation.

The verified [local archive descriptor](evidence/archive.json) and
[summary](evidence/summary.json) refer to archive SHA-256
`d66ab6734cf9706e6293ef9f585bffc644bf02c1b47d9b9d8b533314a07bb5ee`. The run and archive are under the version's ignored `.work`
directory. The local API report and separate finding draft were prepared for
inspection. This run did not record or publish a proofs.rs report.
