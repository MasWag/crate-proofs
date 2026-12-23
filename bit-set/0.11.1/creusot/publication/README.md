# Recording the bit-set 0.11.1 Creusot selection

The [recording crate](crate/) contains the profile's Rust sources and
Why3find configuration. Its manifest changes the package name to `bit-set`
and drops the native-test dev-dependency on the published release. The
checker compares the remaining dependency versions and checksums with
the profile lockfile.

The [selection](record.py) starts with the closed modules in
[targets.json](../targets.json). It omits both `clone_from` bodies because
their trait refinements are unresolved, and the three byte-construction
wrappers because their nested byte-packing loop remains open. The selection
keeps all contracts in the source. [Results](../results.md) describe the
separate local profile, assumptions and preconditions.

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
