# Recording the network and iterator contracts

The [managed evidence](../aeneas/profiles/default/results.md) includes the
extraction and supporting theorems. Recording performs a new Lake build
and checks the 160 mapped theorems. It does not repeat the native observations.

Follow the [shared recorder setup](../../../verification/aeneas-recorder.md)
at revision `9272bb9`. Before building the recorder, apply the additional
[cache patch](recorder-cache.patch) in the disposable proofs-rs checkout.

```sh
git apply "$CRATE_PROOFS/ipnet/2.12.2/publication/recorder-cache.patch"
```

Leave `AENEAS_PUBLICATION_PACKAGE_CACHE` unset. The optional
`IPNET_LAKE_DEPENDENCY_CACHE` points to the trusted Lake package cache.
The patch checks the other Git dependencies against the pinned revisions,
URLs and tracked files. It never links a cached Aeneas checkout. The CLI
prepares the two pinned source patches in its detached snapshot and builds
the patched Lean backend there. As with the shared cache, ignored build
products require trust in the source of that cache.

Use a clean checkout of the pushed source at revision `8031b880`, with
the recorder first on PATH. Start at the repository root.

```sh
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
cd ipnet/2.12.2/aeneas/profiles/default/proofs
cargo proofs run --manifest-path ../../../../Cargo.toml \
  --proofs-config aeneas/profiles/default/proofs.toml -- lake build
```

After a successful run, apply [the editorial update](editorial.patch) from
the repository root of the same recording checkout. The patch can be read
from the newer index checkout. It updates the description of the December
evidence while preserving the three findings, tool configuration and all
theorem mappings. Select the exact recorded run for the publication dry run.
