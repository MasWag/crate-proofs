# Borrowed iteration on the release source

From the version directory, prepare the [default profile](../../README.md)
and run `bash aeneas/range/verify.sh`. The supplement uses its prepared Lake
dependencies, the [iterator specifications](../profiles/iter/proofs/IterSpecs.lean)
and default features on macOS arm64. The broad IntoIterator selector in
[extract.py](extract.py) finds the borrowed implementation as well as
unrelated items. The generated types and functions are pinned and compiled
unchanged. No declarations from external templates are imported.

[RangeProofs.lean](RangeProofs.lean) checks four release methods.

* `shared_iter` shows that converting a shared vector reference to an iterator
  keeps that vector and yields its complete logical bit sequence.
* `clone_iter` shows that the derived clone preserves the whole iterator.
* `hint_iter` gives the exact remaining bit count for both bounds.
* `nth_iter` returns the indexed remaining bit, or none if exhausted, and
  leaves exactly the suffix after dropping that index plus one.
  This includes skipped positions beyond the end and addition overflow.

The first result requires a valid vector. The last two require a valid
iterator whose range end is within the vector. These use the existing
lawful block premise. The clone result needs no invariant.

[FunsExternal.lean](FunsExternal.lean) supplies the library semantics for
cloning a usize range, its exact size hint, its nth step and Option chaining.
For nth, the mathematical sum is tested against the exclusive range end.
An overflowing usize sum necessarily fails the test. On failure the cursor
becomes the end. On success the new cursor fits because it is at most the
end. These models were compared to the [pinned core sources](core.sha256).
Their Rust correspondence remains trusted. Trait filtering omits dictionary
fields for the two overrides, whose generated definitions are checked directly.

Fresh replay `range.COg8t5pW` on 2026-12-25 matched both generated files and
the before and after fingerprints. The four [audited theorems](Audit.lean)
used only `propext`, `Classical.choice` and `Quot.sound`. Native tests are
recorded separately in the [predicate supplement](../predicates/README.md).

## Remaining comparison gap

`eq_vec` also uses a cloned slice iterator. Adding `crate::BitVec::eq_vec`
to the managed iter selection causes the pinned Aeneas translator to reject
the associated type constraint of `Iterator::cloned` at
`SymbolicToPureTypes.ml` lines 1004–1005. Excluding that method loses the
call at `src/lib.rs` line 1585. No partial extraction is used. The existing
adapted proof remains the comparison result.
