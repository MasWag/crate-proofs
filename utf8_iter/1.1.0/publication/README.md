# Recording the utf8_iter 1.1.0 reports

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with
[the recording patch](recorder.patch). From the proofs-rs checkout, build
with `cargo build --locked --manifest-path cli/Cargo.toml`.
Record from a clean, pushed checkout outside any competing Cargo
configuration. Keep the recording manifest paths stable through submission.

## Aeneas and Lean

The [recording package](aeneas/crate/) contains the adapted Rust
package and dependency, the Lean proofs, and the generated model checked by
the [managed profile](../aeneas/profiles/default/results.md). The generated
module is at an ordinary Lake path with the same bytes as the accepted
extraction. Compilation expands the selected Rust APIs, including a trait's
provided method and inherent methods on generic types. Recording audits the
18 mapped theorems and checks all 64 named theorems when Lake builds the audit
module.

With Rust 1.94.1 for API discovery, from `aeneas/crate/proofs/` run:

```sh
RUSTUP_TOOLCHAIN=1.94.1 cargo proofs run --manifest-path ../Cargo.toml -- lake build
```

`AENEAS_PUBLICATION_PACKAGE_CACHE` can point to prebuilt pinned Lake dependencies.
The recorder checks each dependency's revision, origin and tracked working
tree. Lake rebuilds the local modules from committed sources. The
[original execution archive](evidence/498ce6533c812ee3a8628ac6c2187dcc44a92226301b74227553a9b11f0bb9be.tar.gz)
records the extraction and verification run separately.

## Creusot

The [recording package](creusot/crate/) preserves the exact workspace inputs
from the archived [Creusot run](../creusot/results.md). With the pinned
Creusot 0.14.0 launcher and its matching installation on the recording
machine, run from `creusot/crate/`:

```sh
RUSTUP_TOOLCHAIN=nightly-2026-08-03 cargo proofs run -- python3.11 scripts/import-proof-run.py
```

The importer checks the
[original archive](evidence/b63482a7bacdea4a9ac03496020a27cd273c52ca73a0c218c3512111541f41c7.tar.gz),
every member, and the original compiled workspace inputs. The existing audit
also checks the historically pinned external inputs and tooling at the
recorded local paths, reconstructs all 229 roots across 103 CoMA targets,
and checks the saved proof trees and Why3 sessions. This recording checks
existing evidence and invokes no solvers or native tests.

The [explicit API map](creusot/crate/archive-mappings.json) links 34 adapted
byte-wrapper methods and two adapted byte-slice extension methods to their
release API identities and the verified source spans. The native Rust trait
forwarders and the release code have separate correspondence limits. The 18
valid-string specialization methods remain supplementary to the service API
claims.
