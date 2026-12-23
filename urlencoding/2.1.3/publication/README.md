# urlencoding 2.1.3 recording packages

Apply recorder.patch to proofs-rs revision 9272bb9c36c57f9f0dea6ccb95c435092a84bbcb
and build the CLI with cargo build --locked in cli. Put its target/debug on PATH.
The recorder handles generic API discovery and checks the complete Lean theorem
inventory. Its Creusot import maps the nine selected adaptation bodies to the
release API names after checking the archived run. Neither verifier was edited.

From aeneas/crate/proofs use Rust 1.94.1 and run
`cargo proofs run --manifest-path ../Cargo.toml -- lake build`.
AENEAS_PUBLICATION_PACKAGE_CACHE optionally points at pinned Lake dependencies.
The Lean build checks the adapted code's previously extracted model.
The original extraction evidence is under evidence, keyed by the archive hash
in ../../aeneas/profiles/default/evidence/archive.json relative to evidence.

For Creusot use the installation described in ../creusot/README.md. From
creusot/crate run `cargo proofs run -- python3.11 scripts/import-proof-run.py`.
This audits the original solver sessions and tool fingerprints from run-qzmdbedx
on the recording host. To repeat the solver run use ../creusot/scripts/verify.py
from the maintained Creusot workspace instead. See ../creusot/correspondence.md
for the assumptions and differences from the release.
