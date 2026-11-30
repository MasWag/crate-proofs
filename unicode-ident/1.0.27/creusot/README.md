# unicode-ident 1.0.27 with Creusot

This workspace checks the public `char` contracts of an explicit source
adaptation of the checksum-pinned release on `aarch64-apple-darwin`.
The contracts require termination and exact Unicode 18.0.0 membership
without a caller precondition. The [specification](specification.md)
describes the independent reference, the [assumptions](assumptions.md)
describe the standard-library boundary, and the
[correspondence record](correspondence.md) describes the adapted code.

The [current results](results.md) record which proofs closed and which
release probes failed. The adjacent Aeneas profile retains its own
toolchain, theorem claims and historical evidence.

## Reproduction

Add the pinned Creusot 0.14.0 launcher and matching Why3 tools to `PATH`
and set `CREUSOT_DATA_HOME` to their installation. The
[tool lock](toolchain.lock.json) identifies the exact compiler,
provers, and Why3 prelude used. Have Rust `nightly-2026-08-03` and
`1.94.1` installed and the locked Cargo dependencies available offline.
Restore the release and checksummed Unicode data using the version's
[source setup](../scripts/setup.sh) before verifying.

From the repository root, invoke:

```sh
python3.11 unicode-ident/1.0.27/creusot/scripts/probe-release.py
python3.11 unicode-ident/1.0.27/creusot/scripts/verify.py
```

The runner prepares a fresh neutral Cargo workspace, checks the complete
generated target inventory, invokes Why3find without reading cache results,
and audits positive root goals and proof sessions. The native runs are
separate stages. Run both commands with the same identified launcher.
