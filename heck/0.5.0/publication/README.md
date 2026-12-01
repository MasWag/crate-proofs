# Record heck 0.5.0 with Aeneas and Lean

The [recording crate](default/crate/) contains the checksum-verified Rust
release and the accepted, byte-exact generated Lean files. Its Cargo manifest
points directly to the release files. The portable Lake configuration selects
the accepted Aeneas revision from its official Git repository. The
[profile results](../aeneas/profiles/default/results.md) link the accepted
proof run, source adaptation and separate native correspondence evidence.

Use cargo-proofs 0.5.0 with the [recorder patch](../../../adler/1.0.2/publication/cargo-proofs-0.5.0-adler-heck.patch).
From `publication/default/crate/proofs`, record on `aarch64-apple-darwin`.

```sh
cargo proofs run --manifest-path ../Cargo.toml -- lake build
```

The standard Lake build checks all [seven audited roots](default/crate/proofs/theorems.json).
Three public forwarding theorems appear as API claims. Two scanner
implementation theorems and two specifications support the reported
supplementary guarantee for classified inputs. Their exact statements are
in [Specs.lean](default/crate/proofs/Specs.lean),
[NextBoundaryProof.lean](default/crate/proofs/NextBoundaryProof.lean)
and [ScannerProof.lean](default/crate/proofs/ScannerProof.lean).
The API claims use only the unchanged release forwarding bodies.

An optional `AENEAS_PUBLICATION_PACKAGE_CACHE` points to the pinned Lake
dependencies named in `crate/proofs/lake-manifest.json`. Keep the absolute
manifest path stable through recording and submission.
