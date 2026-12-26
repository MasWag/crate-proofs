# Eleven bit-vector operations on release code

The [joint extraction](extract.py) starts at the original methods in
bit-vec 0.10.2 with default features on aarch64-apple-darwin. The
[recording](../../publication/recordings/mutation/proofs.toml) associates
one theorem with each public method. The replay checks the generated
methods and the [eleven theorem roots](Audit.lean) separately.

## What the model proves

For a valid vector, each successful edit preserves the exact block count
and zero padding required by the representation invariant.

* [Growing](Grow.lean) preserves the old prefix, fills the unused part of
  the last word as needed and repeats the requested bit for the extension.
  The proof also checks failure when the new length overflows.
* [Splitting](Partition.lean) returns the suffix and leaves the prefix.
  The [iterator invariant](Split.lean) relates successive adjacent words
  to the shifted suffix when splitting inside a word. An index past the
  end fails.
* [Appending](Join.lean) concatenates the logical bits and empties the
  second vector. It covers the aligned and misaligned cases and checks
  length overflow.
* The replay reuses [insertion](../insert/README.md),
  [whole-vector edits](../wordops/README.md),
  [truncation and pop](../shorten/README.md) and
  [byte export](../edits/README.md) under the joint extraction.
  Byte export covers every valid length, including lengths for which
  adding seven would overflow.

## Trusted boundary

The proofs assume the default profile's validity and LawfulBlock premises,
faithful translation and correspondence of the standard-library models.
The [external definitions](FunsExternal.lean) and [types](TypesExternal.lean)
represent repeated copyable words by a list, specialize extension to that
iterator, and model a fully consumed full-range drain in source order.
The model assumes successful allocation and abstracts capacity and drop effects.
It distinguishes mutable last-element writeback from ordinary option unwrapping
using a separate type for the mutable result. [Check](Check.lean) checks the
specialized formatting calls against the pinned library by definitional equality.
The script specializes a binder in the copied Basic proof to the debug model.
The generated Lean and the release Rust remain unchanged. Overflow claims use
checked arithmetic. Panic text and state after failure are outside scope.

The [remove investigation](../edits/README.md) documents a lost mutable
writeback during translation. The joint package makes no claim for remove.

## Replay

Prepare the default profile as in the [version instructions](../../README.md).
From the version directory run `bash aeneas/mutation/verify.sh`. Use the
printed replay path as REPLAY. Copy the standalone package to a fresh BUILD
directory, supply its pinned Lake dependencies and run `lake build` there.
From the version directory run

```sh
python3.12 ../../verification/check-recording.py publication/recordings/mutation \
  --replay "$REPLAY" --build "$BUILD"
```

The native library tests ran separately with default features (61 passed)
and all features (64 passed). See [whole-vector validation](../wordops/README.md).

On 2026-12-26, replay `mutation.VvgG0Ext` matched the pinned generated
hashes and input snapshots. All eleven generated methods and eleven
mapped theorem roots used only `propext`, `Classical.choice` and `Quot.sound`.
The standalone build passed and the recording checker matched all eleven
mappings to those sources and audited their theorem dependencies.
