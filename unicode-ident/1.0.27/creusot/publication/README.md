# Record the unicode-ident Creusot proof

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with the
[recorder patch](cargo-proofs-0.5.0-unicode-ident-creusot014.patch).
The patch SHA-256 is `dada5b1f569174c3cc29b85d7443e7030e6c9e72f5aee96e454500949be314cf`. The patch enables the exact
archival import command for this crate, resolves Rust's file-relative
`#[path]` on external modules, and maps the two reviewed public bodies.

The published source must be a clean Git commit containing the
publication crate. Its Cargo files and Rust sources are materialized
from `staged-input/` in the original [audit archive](../evidence/archive.json).
The importer restores that archive by its pinned digest, validates its
original proof, tool and input identities, compares the materialized package
bytes with the audited bytes, and uses the pinned Why3 installation to
reconstruct root names for all 856 Coma files. It checks every root and
proof tree against the archived JSON/XML. The publication maps the adapted
`is_xid_start` and `is_xid_continue` contracts.

Build the patched recorder with `cargo build --locked --manifest-path cli/Cargo.toml`.
Use the Creusot environment in the [profile](../README.md)
and set `UNICODE_IDENT_PROOF_ARCHIVE_STORE` to the directory containing
the original content-addressed archive. Run from the materialized
`publication/crate` directory with its own `proofs.toml`.

```sh
cargo proofs run -- python3.11 scripts/import-proof-run.py
```

This records an import of the original Creusot verification. The record
carries the original manifest digest, run identifier and audited counts.
Its logs come from the original compiler and the prover batch that
includes both public bodies, with local path prefixes normalized. Keep
the absolute manifest path stable through recording and publication.
