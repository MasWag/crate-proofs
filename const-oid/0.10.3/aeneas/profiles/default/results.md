# Managed verification results

The 2026-12-13 offline run `default-da5cy701` passed on
`aarch64-apple-darwin` with no optional crate features. It regenerated the
maintained `OidCore.lean` byte for byte, cleaned and built the local Lake
package, audited 21 named theorems, and found identical input fingerprints
before and after verification. The theorem audit permits only `propext`,
`Classical.choice`, and `Quot.sound`.

Seven entries are public method contracts. They cover canonical base-128 byte
append and the stored length in `ObjectIdentifier::push_arc`, single-step
`Arcs::next`, `ObjectIdentifier::{as_bytes,starts_with}`, and
`Buffer::{len,as_bytes,eq}`. The internal root and tail decoder, digit encoder,
counterexamples and mathematical bridges are included in the audit as separate
theorems. The [specification](specification.md) describes the input conditions,
source adaptations and gaps. The crate's public dotted parser remains unproved.

Native Rust 1.94.1 separately ran eight comparisons in each combination of
release and derived source, and debug and optimized builds. All four test
invocations passed. The test set includes 32,520 supported-root OIDs compared
against an independent encoder in each invocation. The repository-native
harness and the [findings](../../../verification/findings/) record what was
observed on the crates.io release. The formal results apply to the
[adapted extraction source](../../../verification/adaptation/extraction.patch).
All-input equivalence to the release remains open.

Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f` have empty tool patch sets. The managed
host store was rebuilt for the current macOS SDK with the pinned OCaml packages
and neutral Cargo configuration. Extraction used Rust nightly-2026-09-17. Lean
used version 4.35.0. The preparation patch in the tool lock applies to
cargo-proofs, independently of the two translation tools.

The [summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
identify the exact archived input fingerprint and accepted outputs. The archive
is retained only in the version workspace's ignored `.work/evidence-archives`.
The managed test did not record a proofs.rs run. The local cargo-proofs
preflight reached the Lake dependency check and rejected the materialized path
dependency because this profile has no CLI preparation configuration. Callable
discovery and recording are therefore unvalidated.
