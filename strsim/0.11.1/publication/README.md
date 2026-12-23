# Record the strsim 0.11.1 reports

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with
[the recorder patch](recorder.patch). Build with
`cargo build --locked --manifest-path cli/Cargo.toml`.
Record from a clean, pushed checkout outside any competing Cargo
configuration. Keep the absolute manifest paths stable through submission.

## Aeneas

The [package](aeneas/crate/) compiles the registry Rust source for API
discovery. The generated Lean model and proofs match the accepted
[Aeneas profile](../aeneas/profiles/default/results.md). The package builds
all three proof modules and checks their theorem declarations and axiom
dependencies. The recorder maps the unchanged `generic_hamming`. The two
scalar-slice kernel theorems remain supplementary.

Use Rust 1.94.1 for API discovery and the Lean toolchain pinned in the
package. From `aeneas/crate/proofs/` run:

```sh
cargo proofs run --manifest-path ../Cargo.toml -- lake build
```

The optional `AENEAS_PUBLICATION_PACKAGE_CACHE` points to prebuilt Lake
dependencies under their package names. The recorder checks each pinned
revision, origin and tracked working tree before reusing it. Lake builds
the local models and proofs from source.

## Creusot

The [package](creusot/crate/) preserves the staged workspace inputs from the
original Creusot run. Read the [results](../creusot/results.md),
[assumptions](../creusot/assumptions.md) and
[source correspondence](../creusot/correspondence.md) for the scope.
The recorder maps four adapted string entry points to their archived proof
results and adapted source spans.

Use the original Creusot 0.14.0 installation and pinned model inputs.
With its launcher on `PATH`, run from `creusot/crate/`:

```sh
cargo proofs run -- python3.11 scripts/import-proof-run.py
```

The importer restores the committed archive, checks its digest and each
member, and invokes the original read-only audit. The audit checks retained
workspace inputs, the original installation and inputs, all 25 CoMA targets
and all 86 closed roots against the proof trees and Why3 sessions. It uses
the original absolute snapshot paths for the external input and tool checks.
This is a historical proof import. No solvers or native differential tests
are rerun by the recorder.

The [evidence directory](evidence/) holds both original archives, named by
their SHA-256 digests. The frozen [Aeneas](../aeneas/profiles/default/evidence/archive.json)
and [Creusot](../creusot/evidence/archive.json) descriptors were generated
while the archives were retained locally.
