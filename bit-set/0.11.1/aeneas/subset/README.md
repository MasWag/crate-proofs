# Inclusion on the original bit-set 0.11.1 iterators

This local Aeneas supplement verifies the release implementations of
`BitSet::is_subset` and `BitSet::is_superset` in `src/set.rs`, lines 667–682.
It uses the locked bit-vec 0.10.1 dependency, `--no-default-features` and
`aarch64-apple-darwin`. No edits to either crate or to generated Lean are needed.

## Coverage and assumptions

[Contracts.lean](Contracts.lean) states C21 and C22 of the
[default specification](../profiles/default/specification.md). For any
two valid sets, the calls return successfully and decide inclusion in the
requested direction. Lengths can differ. Empty sets, partial final words
and zero-filled excess storage are included.

* `SubsetProofs.is_subset` and `SubsetProofs.is_superset` use the default
  [u32 model](../profiles/default/proofs/Model.lean) under `LawfulU32`.
* `SubsetProofs.u8_contracts`, `u16_contracts`, `u32_contracts`,
  `u64_contracts` and `usize_contracts` each prove both methods under
  `WordModel.Laws`, plus existence of an operator dictionary satisfying
  those laws. The bit width, zero, cloning, bitwise AND and equality laws
  are assumptions about primitive Rust implementations. Lean checks the
  witnesses and the connection to the default u32 contracts.
* Validity requires exactly the rounded-up block count and zero padding
  beyond the logical length. There is no additional length restriction.

[Trace.lean](Trace.lean) derives the list seen by `zip` and `skip` from
iterator steps and proves short-circuiting `all` returns the universal
predicate. [Subset.lean](Subset.lean) connects the extracted block iterator
and both release closures to the two tests. Every pair of overlapping
words must satisfy `left & right == left`, and every further left word
must be zero. [Arithmetic.lean](Arithmetic.lean) proves these tests jointly
equivalent to inclusion and checks the block-count calculation even near
`usize::MAX`. It generalizes arithmetic from the adapted profile without
importing any rewritten program bodies. Separate intersection iterators
and `is_disjoint` are outside this proof.

## Library boundary

The extraction includes `BitVec::len`, `BitVec::blocks`, `Blocks::next`,
`util::blocks_for_bits`, `Iterator::skip` and `Skip::new`. Aeneas supplies
the slice and zip iterator models. The [counts supplement](../counts/FunsExternal.lean)
provides the shared `Option::cloned` and `Iterator::all` models.
[FunsExternal.lean](FunsExternal.lean) models the first `Skip::next` by
advancing to the requested element or exhaustion, then resetting the skip
count. The correspondence of these models to the [pinned core sources](core.sha256),
including specialized `try_fold` implementations, is trusted.

The translator warns that its iterator dictionary lacks `zip`, `skip`,
`all` and `size_hint` fields. Calls to the first three are explicit in
the generated functions. Only `next` is needed through the dictionary.
The size hint is unused by the inclusion proofs. No generated template is
imported.

## Replay and evidence

Prepare the default managed profile as in the [version README](../../README.md)
and keep the sibling counts supplement present. Run from the version root
with Python 3.11 or newer.

```sh
bash aeneas/subset/verify.sh
```

On 2026-12-25, run `subset-0HuO2RIr` checked the release file inventory, the bit-vec archive, tool
and core hashes, and [both generated files](generated.sha256). A fresh
build with Lean warnings treated as errors passed [eight audits](Audit.lean)
covering the seven inclusion roots and the existing `LawfulU32` witness.
Only `propext`, `Classical.choice` and `Quot.sound` occurred. The input
fingerprints matched before and after the run. This supplement leaves
the existing report mappings unchanged.

Separately, the release integration test `test_bit_set_subset` passed once
in each of the following native configurations.

```sh
cargo +1.94.1 test --offline --locked --test set test_bit_set_subset
cargo +1.94.1 test --offline --locked --all-features --test set test_bit_set_subset
```
