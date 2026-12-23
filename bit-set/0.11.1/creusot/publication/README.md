# Recording the bit-set 0.11.1 Creusot selection

The [recording crate](crate/) contains the Rust sources from `run-hpay5hhp` and
Why3find configuration. Its manifest changes the package name to `bit-set`
and drops the native-test dev-dependency on the published release. The
checker compares the remaining dependency versions and checksums with
the profile lockfile.

The [selection](record.py) uses the [original inventory](../evidence/run-hpay5hhp/targets.json).
When the report was recorded, both `clone_from` refinements and the nested
byte-packing loop were open. The recording excludes both `clone_from` bodies
and all byte constructors. The [checker](check.py) compares the recording
crate against the original verified source hashes, the archived selection
against its proof evidence, and both commands against their historical
module lists. [Current local results](../results.md) include a later proof
of byte construction outside report 81.

## Published selection

[Report 81](https://proofs.rs/report/81) records 24 set and utility modules.
The broader local check closes 245 roots across 104 modules. Its verification
copy exposes a bundled bit_vec module that the release does not export.
The [release recorder](record_release.py) excludes those module paths
from the command. Only BitSet Clone and Default mapped to public entries.
Both apply to the u32 specialization. The other checked operations described
in the report have no separate public API entries.

Use the [0.5.0 recorder build](../../../../verification/aeneas-recorder.md)
with the pinned Creusot environment. Put its binary directory first on PATH
after sourcing the environment. From the profile directory run
`python3.11 -B publication/record_release.py`. Check the resulting SARIF and
the two expected bindings with `cargo proofs publish --dry-run` in
`publication/crate`. This command authenticates with proofs.rs.

## Broader local selection

With the unmodified cargo-proofs 0.4.1 and the pinned Creusot environment,
start at the profile root in a clean checkout of the pushed source.

```sh
source scripts/env.sh
python3.11 publication/check.py
python3.11 publication/record.py
```

The recorder requires a source remote, creates its own detached checkout
and may map only part of the selected proof files to API entries. Inspect
the saved SARIF results and mappings before publication. The script
records evidence only. The 0.4.1 report schema does not support findings.
