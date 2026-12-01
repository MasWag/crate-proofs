# Record the Adler-32 1.2.0 verification reports

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb`. Apply the matching patch to a
separate checkout for each recorder, then build each with
`cargo build --locked --manifest-path cli/Cargo.toml`. Keep the absolute
manifest paths stable through recording and submission. Run both tools from a
clean, pushed source checkout outside any competing Cargo configuration.

## Aeneas and Lean

The [recorder patch](aeneas-recorder.patch) has SHA-256
`5e18de63b50810406aba9bbd49eedf022ca997f07e03919a76e6cdb0e0c49888`. It
builds the selected Lake default targets, checks the exact audit inventory,
and uses compiler API discovery with a function-item probe for the inherited
`Clone::clone_from`. The [recording package](aeneas/crate/) contains the
release Rust bodies, the accepted generated model and proof modules, and an
additional [audit module](aeneas/crate/proofs/PublicationAudit.lean) that
checks the 27 inventory theorem declarations and their axiom dependencies.
The original extraction and accepted evidence are described in the [managed
results](../aeneas/profiles/default/results.md).

From `aeneas/crate/proofs/`, use Rust 1.94.1 for Cargo discovery and the Lean
version in the package's `lean-toolchain`:

```sh
cargo proofs run --manifest-path ../Cargo.toml -- lake build
```

The optional `AENEAS_PUBLICATION_PACKAGE_CACHE` points to prebuilt Lake
dependencies. The recorder checks their pinned Git origins and revisions and
the tracked-file state before use. Lake rebuilds the local proofs from source
and the recorder records the 10 public API claims.

## Creusot

The [recorder patch](creusot-recorder.patch) has SHA-256
`cf546d5d614c7bae9cb5b3f99dcde88bb6630b95865fea4bf336a999d6006b4b`. It
requires the committed audit script and records only the reader API at the
adapted source span. The [recording package](creusot/crate/) preserves the
retained build inputs. See the [managed results](../creusot/results.md) and
[release correspondence](../creusot/correspondence.md) for the model and
scope.

Set `ADLER32_PROOF_ARCHIVE_STORE` to the directory containing the original
archive in the [descriptor](../creusot/evidence/archive.json). Use the
original Creusot 0.14.0 installation and archived model inputs, set
`CREUSOT_DATA_HOME`, and put the pinned launcher on `PATH`. From
`creusot/crate/`, run:

```sh
cargo proofs run -- python3.11 scripts/import-proof-run.py
```

The importer reaudits the archived inputs, all 24 generated targets and 51
closed roots, and the Why3 sessions. The recorder imports the original
compiler and prover logs and anchors the reader's eight roots to the adapted
function. The import does not rerun SMT or native tests.
