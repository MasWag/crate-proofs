# adler32 1.2.0

Local Aeneas and Lean verification of the latest non-yanked crate release
observed in the crates.io sparse index on 2026-12-01.
The downloaded archive matches the index checksum and is restored unchanged
from the [source lock](source.lock.json).

- [Specification](specification.md)
- [API coverage and exclusions](aeneas/profiles/default/coverage.md)
- [Local report draft](aeneas/profiles/default/proofs.toml)
- [Managed results](aeneas/profiles/default/results.md)
- [Large-window removal finding](verification/findings/ADLER32-001.md)
- [Registry resolution](verification/release-resolution.json)

From this version directory, run:

```sh
bash scripts/setup.sh
bash scripts/verify.sh
```

Use `--offline` after the archive, toolchain, Cargo dependencies, and Lean
dependencies have been prepared. The scripts require Python 3.11 and the
prerequisites described in the [managed runner guide](../../verification/aeneas-management.md).
The routine retains each run under `.work/runs/`. It checks source and tools,
regenerates the two feature selections, compares the models byte-for-byte and
audits the named Lean theorems. It separately runs the published default
feature Rust tests, a no-default-feature native build check and native
differential controls. No publication step is part of this workflow.

The inherited repository Cargo patch for Creusot is unused by this package.
The runner records configuration hashes and checks equality of locked Cargo
metadata from this workspace and an external working directory. The current
local tool cache has the equivalent Aeneas remote URL without the `.git`
suffix. To reuse that particular cache, pass a process-local Git URL rewrite
for setup and verification. Fresh canonical checkouts need no rewrite.

```sh
export GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0=url.https://github.com/AeneasVerif/aeneas.git.insteadOf
export GIT_CONFIG_VALUE_0=https://github.com/AeneasVerif/aeneas
```
