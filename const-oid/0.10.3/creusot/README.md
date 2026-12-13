# Checking the OID core with Creusot

This independent workspace checks selected Rust bodies adapted from the
[release](../source.lock.json). Read the [behavioral specification](specification.md),
[front-end probe](../verification/creusot-probe.md) and [results](results.md)
together. The [Aeneas profile](../aeneas/profiles/default/results.md) has a
different extraction source and theorem inventory.

## Reproduction

Use the parent version's setup to populate the checked source and archive
in `../.work`. On macOS arm64 install the binaries and prelude matching
[the tool lock](toolchain.lock.json), including rust-src for the pinned nightly.
The default installation is under `~/.local/share/creusot-v0.14.0`, with
`cargo/bin/cargo-creusot` and `data/` as siblings beneath that root. Set
`CREUSOT_DATA_HOME` to the data directory for a different installation.
Pre-fetch the locked Cargo dependencies from a neutral directory. The runner
uses offline Cargo and stages the inputs outside the repository to avoid an
ancestor Cargo patch. Why3 needs local Unix socket access.

Run from this directory with Python 3.11.

```sh
python3.11 scripts/verify.py
```

The runner checks model sources against their Cargo archives, uses a fresh
workspace, compiles the library and enumerates the Why3 goals from Coma.
It compares the complete module and root inventory with `targets.json`.
It runs Why3find without a proof cache and checks both the result trees
and valid Why3 session proofs. Generated roots include helper calls,
standard-library specifications and trait refinements. Their count is
not a method count. The independent native checks build the release and
adapter in debug and optimized configurations.

Inspect the printed run directory under `.work/runs`, including `result.json`,
`inputs-before.json`, `inputs-after.json`, `verif` and the logs. A successful
exit requires the formal and native runs to pass. The optional `--inventory`
mode only produces a draft for review after changing the source.
