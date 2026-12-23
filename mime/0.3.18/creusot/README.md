# mime 0.3.18 with Creusot

This workspace verifies release bodies that the unmodified Aeneas toolchain cannot
translate because they use `str`/`String` operations. Start with the [results](results.md),
the [contracts](specification.md), the [release correspondence](correspondence.md) and the
[translation probes](verification/translation.md).

The [release lock](../source.lock.json) pins the crates.io archive; the restored source and
archive stay under the parent `.work` directory. The [tool lock](toolchain.lock.json)
identifies the local Creusot 0.14.0 installation, its compiler, the prover files and the
native test toolchain (the same installation as the repository's other Creusot targets).
No Aeneas environment is involved. Run, from this directory:

```sh
python3.11 scripts/verify.py
```

The runner stages a fresh workspace outside the repository Cargo configuration, checks the
release lock, the tool lock and the selected `creusot-std` archives, generates Coma,
inventories the Why3 goals of every module against [targets.json](targets.json), proves
the claimed modules with the prover cache disabled, checks the proof trees and Why3
sessions, runs the native comparison, and compares input and tool fingerprints before and
after the run. Run directories are kept under `.work/runs`.
