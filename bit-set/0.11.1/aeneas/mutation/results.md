# Combined recording evidence

On 2026-12-26 run `mutation-1XaMUJsu` passed on `aarch64-apple-darwin`
with `--no-default-features` and Lean 4.35.0. The selection covers C10
and C11–C14 for `u32`. The [shrink](../shrink/results.md) and
[set-operation](../operations/results.md) evidence describes the
preconditions, library models, trust boundaries, exclusions and separate
native checks. In particular the size bound on each member applies only
to shrinking.

The generated hashes matched. The release inventory and the before/after
snapshots agreed. The [joint audit](Audit.lean) checked all 16 declarations
against the three permitted Lean axioms. The [standalone package](../../publication/recordings/mutation/evidence.json)
built using the pinned local dependencies. Lake suggested adding the
module system to the shared model's Mathlib import. The original model
is unchanged. The independent recording checker compared the built
sources to the replay, checked the five mappings and confirmed each
names a theorem using only the permitted axioms.
