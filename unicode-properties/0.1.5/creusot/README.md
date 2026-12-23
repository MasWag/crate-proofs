# unicode-properties 0.1.5 with Creusot

The five public `emoji` predicates in [the specification](../SPEC.md) terminate and
return the specified Boolean for every Rust `char`. They require no prior classification.
The [report](proofs.toml) lists the exact scalar values and inclusive intervals.
Table lookup, general categories, emoji status and multi-character sequences remain
outside the proof.

## Replay on 2026-12-23

The [evidence summary](evidence/summary.json) records five closed roots in five modules
from the fresh local run `run-q45fex0t`. Why3 reconstructed each expected goal and both
the proof tree and XML session established closure. The cache was disabled.
The local run retained the staged inputs, full Coma files, sessions, logs and before
and after fingerprints under `.work/runs/`. Native Rust 1.94.1 separately passed
three upstream integration tests and one doctest in the annotated crate.

A second neutral copy passed the verification command used for recording. A diagnostic
with the cargo-proofs 0.5.0 scanner and importer mapped the five fresh proof files to
all five named public predicates, each with precondition `true`. This local check
did not create a server report.

## Correspondence

The checker validates the restored release and archive against [source.lock.json](../source.lock.json).
It removes exactly 24 enumerated additions from the annotated `src/lib.rs` and requires
the remaining bytes to match the release. The additions consist of a conditional import,
one blank line, compilation gates excluding unrelated table-based APIs during verification,
and an exact postcondition and termination check for each predicate. No executable body
changed. The table source is byte-identical and remains part of ordinary native builds.
Only Creusot's standard character model is used. No application function has a trusted
contract.

## Reproduce locally

Restore the pinned source in a separate shell from the version directory with
`bash scripts/setup.sh --sources-only --offline` when the archive is cached.
The verifier needs Python 3.11, the [pinned toolchain](toolchain.lock.json), cached Cargo
dependencies and local Unix socket access for Why3. From this `creusot` directory run

```sh
python3.11 scripts/verify.py
```

The runner stages a new workspace under `/private/tmp`, isolates the Cargo invocation
from repository configuration, validates the tools and model archives, compiles with
the lockfile offline, checks the [target inventory](targets.json), verifies each session
and runs the native tests separately. A failed proof or native test returns a nonzero
exit status. The checked-in summary describes the replay above and is not overwritten
by later runs.

This workspace is also the recording package. Preview the command locally with
`bash scripts/record.sh --print`. For an authorized recording on a clean, pushed
commit, use `PROOFS_BIN_DIR=/path/to/recorder/bin bash scripts/record.sh` with
cargo-proofs 0.5.0. The recorder fetches the configured remote and runs the proof in
a detached checkout. It associates local state with the absolute manifest path.
