# Counting bits in the original iterator pipelines

This local supplement checks the release implementations in
`src/lib.rs` lines 1295–1299, 1318–1326 and 2362–2369 with default features on
`aarch64-apple-darwin`. The adapted profile separately checks loop rewrites.

## Contracts and proof

Assume [LawfulBlock and Valid](../profiles/default/proofs/Specs.lean).
The model lists the logical bits in order. Storage has the required number
of blocks and all padding bits are clear. The primitive operator dictionaries
remain trusted through the generic block premise.

* [blocks_next_eq and hint](Blocks.lean) show that `Blocks::next` returns
  the head of the remaining slice and leaves its tail, including exhaustion.
  Both size hint bounds are exactly the remaining length. The hint only
  needs the slice model.
* [ones](Counts.lean) proves that `count_ones` returns the number of true bits.
  This fits in `u64` because it is at most the logical length.
* [zeros](Counts.lean) proves that `count_zeros` returns the number of false bits
  if that count plus padding fits in `u64`. Otherwise the checked sum fails
  with integer overflow before padding can be subtracted. For block width
  `w` and logical length `n`, padding is `(w - n % w) % w`.
  This replaces the adapted proof's conservative size premise with an exact
  condition for checked arithmetic. No claim is made about allocating such
  large inputs or about builds that wrap on overflow.

[Math.lean](Math.lean) reuses the range and popcount lemmas from the
managed proofs. [Fold.lean](Fold.lean) inducts over the remaining slice,
including the empty case and failures of intermediate additions.
[Counts.lean](Counts.lean) connects the two extracted closures and the
padding subtraction to those lemmas.

## Extraction and trust

The replay extends the default selection, checks the restored archive
files and compares the regenerated Lean definitions to [pinned hashes](generated.sha256).
It compiles the unchanged default specifications and two supporting modules
against those fresh definitions. The generated external template is excluded.

The Aeneas iterator dictionary exposes only `next`. The translator warns
about the omitted `map`, `sum` and `size_hint` fields. The two default methods
are called directly in the generated code. The release `Blocks::next`
is extracted, including its call to clone the optional element.
[FunsExternal.lean](FunsExternal.lean) models optional cloning, map creation
and advancement, and integer summation by a checked left fold starting at
zero. The separate slice size hint model is unused by the two counts.
These are trusted library semantics, including the correspondence between
Rust's specialized folds and successive iterator steps. The reviewed core
sources are [pinned](core.sha256). No release or verifier edits are needed.

## Replay and results

From the version directory, prepare the managed default profile as described
in the [workspace README](../../README.md), then run the following commands.

```sh
bash aeneas/counts/verify.sh
cargo +1.91.1 test --locked --offline --lib
cargo +1.91.1 test --locked --offline --lib --all-features
```

On 2026-12-25, fresh replay `counts.pogue4w4` matched both generated files,
compiled all modules with warnings treated as errors and checked all four roots.
Each used only `propext`, `Classical.choice` and `Quot.sound`. The separate
native runs passed 61 default and 64 all-feature library tests. The formal
results apply only to the default feature selection.

The separate managed default replay `default-od03blyu` passed its original
15 theorem audits, the library tests, 47 doctests in each feature selection
and two native reproducer tests. The inventory was updated afterwards to
list the four supplemental roots separately.
