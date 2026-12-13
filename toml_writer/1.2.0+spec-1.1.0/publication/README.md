# Recording the Aeneas profile

The package under aeneas/crate contains the derived Rust sources, pinned Lean
dependencies and the checked proofs. Its PublicationAudit checks every theorem
in the local inventory in addition to the public claims audited by cargo-proofs.
The [recorder patch](recorder.patch) applies to proofs-rs commit
9272bb9c36c57f9f0dea6ccb95c435092a84bbcb. It recognizes inherent methods on generic types during expanded API discovery, adds the audit to the build,
requires all 49 results and supports AENEAS_PUBLICATION_PACKAGE_CACHE for
revision-checked Lake dependencies. It does not modify Aeneas or Charon.
Run cargo proofs run --manifest-path ../Cargo.toml -- lake build from the
package's proofs directory on a clean published branch with this recorder.

The [Creusot results](../creusot/results.md) concern adapters with distinct
signatures and no checked correspondence to public API bodies. They are
supplementary evidence only. No Creusot API mapping is asserted.
