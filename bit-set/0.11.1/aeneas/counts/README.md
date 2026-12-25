# Release proofs for count, len and is_empty

This Aeneas supplement checks the unchanged methods in `src/set.rs` lines
605–622 of bit-set 0.11.1 with bit-vec 0.10.1, on `aarch64-apple-darwin`
with `--no-default-features`. It covers C15 and C16 of the
[specification](../profiles/default/specification.md).

## Contracts and evidence

[Counts.lean](Counts.lean) proves total success on every valid input under
the block laws below.

| Method | Observable result | Generic theorem | Default u32 theorem |
| --- | --- | --- | --- |
| `count` | Cardinality of the finite set | `count` | `count32` |
| Deprecated `len` | Same cardinality | `len` | `len32` |
| `is_empty` | True exactly for the empty set, including positive bit lengths with cleared storage | `is_empty` | `is_empty32` |

[Common.lean](Common.lean) uses the finite set and invariant from
[Proofs.Words](../profiles/default/proofs/Proofs/Words.lean). Storage has
the expected number of words, unused bits are zero and members are exactly
the set bits below the logical length. The generic theorems cover the
crate's `u8`, `u16`, `u32`, `u64` and `usize` words. They assume a block
dictionary whose clone is the identity, whose zero and equality are exact
and whose `count_ones` returns the population count. These laws form the
trust boundary for Rust primitive operations. The `u32` statements use
the managed [Model.lean](../profiles/default/proofs/Model.lean) directly.
Lean checks that T5 implies the required laws and that validity and
membership agree. The audit also checks non-vacuity of both sets of laws.

[Cardinality.lean](Cardinality.lean) partitions the bit range into words.
The sum of the block populations equals the cardinality, which cannot exceed
the logical length. [Execution.lean](Execution.lean) uses the generated
`Iterator::fold` loop equation and induction over the remaining slice to
show that every checked addition succeeds. No additional size premise is
needed. It also checks the short-circuit zero test in `BitVec::none`.
The extracted code includes both closures and `Blocks::next`.

## Standard-library boundary

Aeneas warns that its iterator dictionary only provides `next` and lacks
`fold`, `all` and `size_hint` fields. The generated code calls the default
methods directly. The fold body comes from the pinned Rust source.
A separate diagnostic extraction including `Iterator::all` and `try_fold`
failed on the latter's signature in `iter/traits/iterator.rs` lines 2496–2500.
No output of that experiment is used here.

[FunsExternal.lean](FunsExternal.lean) models `all` by advancing the
iterator and calling the predicate until failure or exhaustion. This
represents the default `try_fold` implementation used by `Blocks`.
It also models `Option<&T>::cloned` by calling clone on present values and
provides the slice iterator size hint, unused by the query proofs. These
library correspondences are trusted. The [core hashes](core.sha256) pin
the reviewed sources. No adapted application body is imported.

## Replay

Prepare the managed default profile with the version's setup and verification
scripts. Then run from the version root with Python 3.11 or newer.

```sh
bash aeneas/counts/verify.sh
```

The runner checks the release inventory, Cargo dependency archive and sources,
pinned tools and [freshly generated files](generated.sha256). It builds in a
new ignored directory using the prepared Lake dependencies, checks the
[roots](Audit.lean) and compares input fingerprints. It leaves the managed
profile, recorder mappings and publication package unchanged.

Run the native checks separately.

```sh
cargo +1.94.1 test --locked --offline
cargo +1.94.1 test --locked --offline --all-features
```

On 2026-12-25 the default and all-feature native runs each passed 24 set tests
and 23 doctests. The all-feature run also passed three serialization tests.

Fresh formal replay `counts-YoPayEcf` passed on 2026-12-25. Both generated
files matched, all modules built with warnings treated as errors, and
all eight audited declarations used only `propext`, `Classical.choice`
and `Quot.sound`. The before and after fingerprints matched.
