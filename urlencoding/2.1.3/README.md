# urlencoding 2.1.3

The [registry lock](source.lock.json) covers the crates.io archive published
2023-07-21 at upstream commit `3cc277fc4e577a0bef99294d7ab9bc85232f0730`.
On 2026-12-14 it was the latest non-yanked release in the
[registry index](https://index.crates.io/ur/le/urlencoding).
The package has no dependencies or optional features.

See the [specification](aeneas/profiles/default/specification.md),
[coverage and results](aeneas/profiles/default/results.md) and
[URL-001 allocation finding](verification/findings/URL-001.md).

## Reproduction

Use the locked macOS arm64 toolchain. From this directory run

```sh
bash scripts/setup.sh
bash scripts/verify.sh --offline
```

AENEAS_LAKE_CACHE may point to a compatible Lake packages directory.
The outer workspace tests the restored release. The independent
[adaptation](verification/adaptation) is used for extraction. The Cargo shim
runs Charon's Cargo build from a neutral directory to avoid inherited patches.
The verifier regenerates the three Lean models, compares them byte for byte
and builds and audits the named theorems. Native observations are separate.

For diagnostic extractions run scripts/probe.sh, scripts/probe-adapted.sh
and scripts/probe-includes.sh with bash after setup. They print the temporary
locations of partial translations. These files are excluded from the proofs.
