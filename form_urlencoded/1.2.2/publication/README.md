# Record the standard Creusot 0.13 archive

This profile uses the [accepted form run](../verification/results.md). The
[API map](api-map.json) links each recorded callable to its checked body. The
importer audits all selected bodies, refinements, laws, and supporting targets.

Use cargo-proofs 0.5.0 at proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with the
[Creusot archive recorder patch](cargo-proofs-0.5.0-creusot-013.patch).
The patch SHA-256 is
`83c07226ab3aacd81b6e289265647025e279a8db99fd41cfdbf5ef2e49c6295d`.
Build the patched recorder with
`cargo build --locked --manifest-path cli/Cargo.toml`.

Record from this version directory in a clean, pushed checkout on macOS arm64.
Use Python 3.11 and a Why3 executable that reads the archived Coma. Set
`CREUSOT_013_PRELUDE` to the loader directory containing the four files under
`creusot/` from Creusot 0.13. For example, the prelude generator at official
Creusot commit `318615be3b8bbc60d1f6d52469ba5c0bdebed4f1` creates the library
under `target/creusot/packages/creusot`. The importer checks all four file
hashes. The locked registry packages with model fingerprints must be present
in the Cargo cache. The procedure also serves the percent-encoding and
httpdate profiles.

```sh
cargo proofs run --manifest-path crate/Cargo.toml --proofs-config proofs-archive.toml -- \
  python3.11 ../../form_urlencoded/1.2.2/publication/scripts/import-creusot-013-archive.py
```

The recorder imports original proof trees and compiler and prover logs. The
read-only audit reconstructs root names with Why3, validates the selected
sessions, and checks the source, Cargo inputs, model files, and log hashes.
The binary hash of the reconstruction tool is recorded separately from the
original Why3 hash. This is an archival audit without SMT execution. The
original proof tools and historical support files remain provenance in the
manifest. Keep the absolute manifest and profile paths stable through
recording and submission.
