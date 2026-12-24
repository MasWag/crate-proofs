# Recording byte construction and copying

This package uses the staged sources of the [release run](../results.md).
Its manifest uses the published name and omits the comparison dependency.
The recorder cannot pass nested Cargo flags, so this manifest disables debug
assertions and overflow checks in its development profile. The two trait
refinements are checked separately by the local release runner.

In a clean checkout of the pushed commit, source `scripts/env.sh` in the
Creusot workspace, put the [recorder](../../../../verification/aeneas-recorder.md)
first on PATH and enter `optimized`.

```sh
cargo proofs run -- cargo creusot --no-cache --why3session -j 2 verif/bit_set_rlib/set/impl_Clone_for_BitSet_u32/clone_from.coma verif/bit_set_rlib/set/impl_BitSet_u32_0/from_bytes.coma verif/bit_set_rlib/set/impl_BitSet_u32_1/from_bytes_general.coma
```
