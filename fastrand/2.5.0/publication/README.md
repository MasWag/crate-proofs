# fastrand 2.5.0 publication

The Aeneas recording maps five explicit public functions in the registry
release. The publication crate uses the release Rust source and Cargo.lock
and appends an independent workspace declaration to its normalized manifest.
Its committed FastrandCore.lean and theorem files are byte copies from the
[verified profile](../aeneas/profiles/default/results.md). The registration
package flattens the target-specific model path and pins the same Aeneas
revision in Lake. It rebuilds the Lean proofs of the committed extraction.
See the original run for regeneration and the native checks.

The [Creusot results](../creusot/results.md) are supplementary. Those functions
receive explicit random inputs instead of advancing an Rng. The verified
signatures cannot support separate claims about the seeded release methods.

The [evidence directory](evidence/) contains copies of the original archives,
including the [Aeneas run](../aeneas/profiles/default/evidence/with-creusot/archive.json)
and [Creusot run](../creusot/evidence/archive.json). Match the filenames to
the descriptors by SHA-256. Their local-only labels describe original storage
at verification time. No verifier was modified.

## Recording

Apply [recorder.patch](recorder.patch) to proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb`. Build with `cargo build --locked`
in cli and prepend cli/target/debug to PATH. The patch adds the
PublicationAudit build target and requires audit markers for the 36 distinct
theorems from the managed inventory. The normal mapped theorem checks still
run. AENEAS_PUBLICATION_PACKAGE_CACHE can point to Lake dependencies with the
pinned revisions and origins and clean tracked files. The crate's own Lean
modules build in a fresh worktree.

From aeneas/crate/proofs use Rust 1.94.1 for Cargo and run

```sh
cargo proofs run --manifest-path ../Cargo.toml -- lake build
```
