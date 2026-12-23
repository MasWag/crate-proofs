# clap_lex 1.1.2 with Creusot

The follow-up targets argument access, encoded-string operations and iterator transitions that were blocked in the [Aeneas study](../README.md). Start with the [results](results.md), [contracts](specification.md), [source correspondence](correspondence.md) and [unmodified-method probes](verification/translation.md).

The [release lock](../source.lock.json) pins the crates.io archive. On the recorded Apple arm64 host, keep the archive and the restored source under the parent .work directory. The [tool lock](toolchain.lock.json) identifies the existing local Creusot 0.14.0 installation, its compiler, the selected prover files and the native test toolchain. No Aeneas environment is needed for the proof. The command below runs in this directory with the locked Cargo dependencies cached and the prover able to use local Unix sockets.

```sh
python3.11 scripts/verify.py
```

The runner stages a new workspace outside the parent Cargo configuration and checks the selected registry dependencies. It generates Coma, inventories Why3 obligations and checks solver trees and fresh sessions without reusing proof results. See the run directory printed by the command for inputs, versions, proof logs and native observations. The comparison script independently builds the archive and the annotated source in debug and optimized modes. The native harness exercises all 65,536 two-byte strings and eleven additional inputs including overlapping patterns, truncated UTF-8 and non-ASCII text. It cannot establish equivalence for all inputs.

Run `bash scripts/negative-control.sh` separately to change the cursor increment in an isolated copy and challenge the same postcondition. This diagnostic expects an open obligation. It leaves both workspaces unchanged.
