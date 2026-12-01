# Creusot fallback for utf8_iter 1.1.0

This profile checks a scalar-producing adaptation of the byte and valid-string
iterators. The [specification](specification.md), [coverage](coverage.md),
[assumptions](assumptions.md) and [correspondence](correspondence.md) describe
the source and claim boundaries. The [results](results.md) identify the
accepted local evidence and unclosed release work.

With the pinned Creusot 0.14.0, Rust nightly-2026-08-03, Why3 and Why3find
activated as described by [the local environment guide](../../../verification/local-macos.md),
run

```sh
python3.11 utf8_iter/1.1.0/creusot/scripts/verify.py
python3.11 utf8_iter/1.1.0/creusot/scripts/audit.py RUN_DIRECTORY
```

The local prover uses a Unix-domain socket. Execution environments that prevent
socket creation cannot run Why3find. Cargo must have the locked archives cached.
The source check uses the existing crate version's pinned restored archive.
The runner stages independent inputs under `/private/tmp`, checks every
generated target with the prover cache disabled, and records proof sessions
and native comparisons separately. The audit reconstructs the root inventory
and checks evidence integrity without replaying SMT proofs.
