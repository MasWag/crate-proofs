# Release replay and assumptions

On 2026-12-26 `shrink-1cBz02m5` passed on `aarch64-apple-darwin` with
`--no-default-features`, the [managed tool pins](../profiles/default/toolchain.lock.json)
and Lean 4.35.0. Both [generated files](generated.sha256) matched. The
[inputs](inputs.sha256) and before and after snapshots matched, and Lean
compiled every module with warnings treated as errors.

The audit checked `Shrink.shrink_to_fit`, its helper `Shrink.scan`, the
generated function `bit_set.set.BitSet.shrink_to_fit` and the existing
`BitSetSat.lawfulU32_satisfiable` witness. Each depends only on
`propext`, `Classical.choice` and `Quot.sound`. Only the first theorem
represents a public API contract.

## Trust boundary

* T1 requires the [input invariant](../profiles/default/proofs/Model.lean).
  The storage length equals the block count rounded up from the logical
  length, and unused bits are clear. C10 separately bounds each member.
* T2 and T3 abstract capacity and assume allocation succeeds. The model
  treats shrinking a vector allocation as preserving all stored values.
* T4 assumes the translation and the Aeneas models of machine arithmetic,
  slice and vector contents, slice iteration, reverse iteration, options
  and returned mutable state. [TypesExternal.lean](TypesExternal.lean) and
  [FunsExternal.lean](FunsExternal.lean) supply explicit models for
  `TakeWhile`, its construction and next step, slice iteration from the
  back, counting, vector truncation and shrinking. Truncation keeps the
  requested prefix. The elements are unsigned words with no drop effects.
  The count model adds one on return from each successful step. Rust
  increments an accumulator as it advances. Correspondence for this
  finite scan with pure comparison, bounded count and no overflow is
  trusted, including the library fold specialization. The relevant
  [standard library inputs](core.sha256) are pinned.
* T5 is the default `LawfulU32` premise. The proof uses its width,
  zero and equality laws. The witness checks satisfiability without
  proving the behavior of the Rust primitive dictionaries.

Aeneas warns that the iterator dictionary omits `rev`, `take_while` and
`count`. The generated calls name their defaults directly. No external
template is imported. An imported Lean name resolution rule qualifies
only `bit_vec.BitVec.set_len` and `bit_vec.BitVec.shrink_to_fit` because
the generated local variable `bit_vec` hides their namespace. Both calls
resolve to their extracted bodies. The generated source is unchanged.

## Separate native checks

The following commands each passed both `test_bit_set_shrink_to_fit`
and `test_bit_set_shrink_to_fit_new` on 2026-12-26. Their capacity
observations are native tests only.

```sh
cargo +1.94.1 test --locked --offline --test set test_bit_set_shrink_to_fit
cargo +1.94.1 test --locked --offline --test set --all-features test_bit_set_shrink_to_fit
```
