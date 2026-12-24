# Recording the ten integer decoders

The [recording crate](crate) carries the same Cargo manifest, lockfile,
proof definitions and solver settings as the [decoder proof](../README.md).
The Creusot recorder scans Rust declarations. In the original module eight
implementations share two macro definitions. The recording copy substitutes
each invocation's integer type in its selected arm so every method has its
own source location. The [checker](check.py) compares this expansion with the
annotated module, checks the release bytes after stripping the proof-only
lines and validates the maintained hashes in the [summary](../evidence/summary.json).

Use the [recorder build](../../../../verification/aeneas-recorder.md) and
the pinned local Creusot installation. Start in a clean checkout of the
source commit, in the parent Creusot directory with the recorder on PATH.

```sh
source publication/env.sh
python3.11 -B publication/check.py
cd publication/crate
cargo proofs run -- cargo creusot --no-cache --why3session -j 4
```

Check the recorded SARIF for the ten concrete `VarInt::decode_var` methods.
The ZigZag helper and eight logic lemmas support these methods. Keep this
selection separate from the adjacent Aeneas workspace.
