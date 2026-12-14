# clap_lex 1.1.2 recording packages

Apply recorder.patch to proofs-rs revision 9272bb9c36c57f9f0dea6ccb95c435092a84bbcb.
Build with `cargo build --locked` in cli and put its target/debug on PATH.
The patch scopes the archive importer and combined Lean audit to these packages.
The verifiers are unchanged.

## Aeneas

Use Rust 1.94.1 in aeneas/crate/proofs and run
`cargo proofs run --manifest-path ../Cargo.toml -- lake build`.
AENEAS_PUBLICATION_PACKAGE_CACHE can point to pinned Lake dependencies.
The recording rebuilds both extracted models and checks all 19 theorems.
Seven map to release methods. The remaining three cursor fragment proofs
and nine adapted byte theorems are supplementary. The release manifest adds
an independent workspace. Original extraction evidence is indexed by
../aeneas/profiles/{default,bytes}/evidence/archive.json. The original runs
used the repository helper snapshotted in evidence/aeneas-extract.py.
For exact extraction replay in a disposable checkout, copy this file over
scripts/aeneas-extract.py at the repository root. Its wider external trait
selector accepts the same standard traits used here.

## Creusot

Use the environment in ../creusot/README.md with the pinned 0.14.0 launcher
first on PATH. From creusot/crate run
`cargo proofs run -- python3.11 scripts/import-proof-run.py`.
This checks archived run run-lyykle4x, including the 222 proof roots, source
and tool fingerprints. It does not rerun the solvers. For a fresh solver run
use ../creusot/scripts/verify.py from the maintained Creusot directory.
See ../creusot/correspondence.md for source adaptations and assumptions.

The Creusot report carries both findings. The original local investigation
records predate the check of prior upstream reports. In particular, the cursor
panic was already discussed in https://github.com/clap-rs/clap/pull/6420.
