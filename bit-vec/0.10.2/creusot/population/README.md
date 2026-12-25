# BitBlock population counts

This local supplement closes all 11 counting bodies left open by the
[original Creusot run](../results.md). The [specification](specification.md)
states the stronger downstream trait requirement. The [model](model.rs)
gives ten trusted standard-library contracts for intrinsic counts. The
recursive prefix bound, crate wrappers, casts, trait refinements and default
subtraction are checked. The 64-bit target matters for usize.

## Replay

Use the release cache and pinned installation described in the
[workspace instructions](../README.md). Run from the Creusot workspace.

```sh
source scripts/env.sh
python3.11 -B population/verify.py
```

The driver makes a separate annotation-only overlay and runs the original
verifier in isolation. It checks the release round trip, named roots,
Why3find and Why3 session evidence and input stability. It requires every
generated root to close. The final retained path under population/.work
contains the logs, staged inputs, result.json and summary.json.

## Evidence

[Run run-0y8ir20a](summary.json) closed 197 of 197 roots across 91 modules.
The [selection](targets.json) claims 184 roots across 84 modules. It retains
all 62 earlier claimed modules and adds 59 roots in 22 modules. Seven
generated modules remain unclaimed. The generic result relates allowed
method outcomes and gives no fixed width for arbitrary downstream blocks.
Whole-vector counts and padding are outside this extension.

A scratch mutation replaced the primitive count_ones call with count_zeros
in the macro body. Why3find left vc_count_ones_u8 open. The intended
version closed the same goal. No release files changed.

Separately, [native checks](check_counts.rs) compared both methods to a
shift-and-add oracle over every u8 and u16 value, one-hot patterns and
their complements, and 65,536 deterministic samples for each wider type.
