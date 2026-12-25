# Shrinking a bit set without losing members

This supplement checks the original `BitSet::shrink_to_fit` in bit-set
0.11.1 (`src/set.rs` lines 394–417) and its calls into the locked bit-vec
0.10.1. The [theorem](Trim.lean) covers the default `u32` block type under
[contract C10](../profiles/default/specification.md). The earlier adapted
proof supplies some arithmetic and representation lemmas. This replay
does not import the adapted Rust translation.

## What changes

Start with a valid set. Every member `m` must satisfy the mathematical bound
`m + 32 ≤ usize::MAX`. Then `Shrink.shrink_to_fit` proves normal return,
validity of the result and preservation of exactly the original members.

The remaining blocks are an unchanged prefix of the input. All discarded
blocks are zero and, if any block remains, its final block is nonzero.
An empty set ends with no blocks and zero logical bits. Otherwise, for
largest member `m`, the logical length becomes `32 × (⌊m / 32⌋ + 1)`.
The logical length can therefore increase. A vector with eight logical bits
and only bit zero set ends with 32 logical bits. The proof makes no claim
about the resulting allocation capacity or about calls outside the size bound.

[Scan.lean](Scan.lean) checks the extracted zero-test closure against every
block visited in reverse. The count never exceeds the slice length. The
[main proof](Trim.lean) uses the maximal zero suffix to bound both the
subtraction and the multiplication, then proves the exact stored prefix and
the bit-vector invariant after `storage_mut` and `set_len`. These are value
and arithmetic guarantees within the Aeneas model. They do not establish
general memory safety for unsafe Rust or allocator behavior.

## Replay

Use the [managed default setup](../../README.md) on macOS arm64, with
Python 3.11 or later and the pinned tools and offline caches. From the
version directory run

```sh
bash aeneas/shrink/verify.sh
```

The [extractor](extract_shrink.py) shares the [counts release checks](../counts/extract.py).
The replay uses `--no-default-features`, checks the pinned generated Lean
files, builds fresh modules and checks all [audit roots](Audit.lean). It
leaves the managed build, published reports and recorder mappings unchanged.
See [results and trusted assumptions](results.md) for the observed replay.
