# Creusot reader proof

This separate workspace verifies the adler32 1.2.0 reader algorithm on
aarch64-apple-darwin using Creusot 0.14.0. The proof applies to a modeled
finite sequence of returning reads and includes a concrete verified reader.
See [specification](specification.md), [model assumptions](assumptions.md),
[scope](coverage.md), [release correspondence](correspondence.md), and
[results](results.md).

Run from a shell with the pinned Creusot launcher on `PATH` and its reviewed
installation directory in `CREUSOT_DATA_HOME`. The launcher, prover, Why3 and
prelude hashes are in [toolchain.lock.json](toolchain.lock.json). Restore the
pinned pristine release using the version's setup before running the checks.
The runner stages a neutral Cargo workspace and records both the proof and
native differential tests. Why3 needs a local Unix socket for its worker.

```sh
python3.11 scripts/verify.py
python3.11 scripts/audit.py /path/to/run-...
```

The first command prints the run directory. The checker audits stored
fingerprints and closed sessions without invoking the provers again.
