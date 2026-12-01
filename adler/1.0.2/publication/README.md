# Record adler 1.0.2 with Aeneas and Lean

The default and no-default-feature packages preserve the checksum-verified
release Rust sources and the accepted, independently regenerated Lean models.
Their Cargo manifests point directly to the materialized release files. Their
Lake manifests select the accepted Aeneas revision from its official Git
repository. The accepted archive descriptors and configuration-specific
limits are documented in the [default](../aeneas/profiles/default/results.md)
and [no_std](../aeneas/profiles/no_std/results.md) results.

Use cargo-proofs 0.5.0 from proofs-rs commit
`9272bb9c36c57f9f0dea6ccb95c435092a84bbcb` with the
[recorder patch](cargo-proofs-0.5.0-adler-heck.patch).
The patch SHA-256 is `e788f2ab48cad8fe8a2ccc076c165c9d887d9a9d8c4bd44483633254e716ce73`.
The recorder examines the compiler's active expansion and checks two
inherited calls against the real public Rust type in the selected Cargo
configuration. The Lean theorem evidence for those calls comes from the
accepted proof modules and their connection theorems.

Build the recorder with `cargo build --locked --manifest-path cli/Cargo.toml`.
From the respective `publication/<profile>/crate/proofs` directories on
`aarch64-apple-darwin`, run these separate recordings.

```sh
# default
cargo proofs run --manifest-path ../Cargo.toml -- lake build

# no_std
cargo proofs run --manifest-path ../Cargo.toml --no-default-features -- lake build
```

Both runs build the local Lean sources and audit all 54 named roots. The 11
API mappings in each profile are recorded as claims. The additional
checked implementation, connection and composition theorems are listed in
that profile's `crate/proofs/theorems.json` and checked by
`crate/proofs/PublicationAudit.lean`.

An optional `AENEAS_PUBLICATION_PACKAGE_CACHE` points to the pinned Lake
dependencies named in `crate/proofs/lake-manifest.json`. Their Git revision,
origin and tracked files are checked before use. Keep each absolute manifest
path stable through recording and submission.
