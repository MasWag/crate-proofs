# Access, mutation and construction on release bodies

From the version directory, prepare the [default profile](../../README.md)
and run `bash aeneas/access/verify.sh`. The replay shares the
[counting extraction](../counts/extract.py), checks its pinned generated
files and builds fresh copies of the [default contracts](../profiles/default/proofs/Specs.lean)
and their supporting proofs. The target is macOS arm64 with default features.

## Results

For valid vectors over a lawful block instance, the audited contracts cover

* `set` replacing one logical bit and preserving validity, with a separate
  proof of panic on out-of-range indices.
* `push` appending the requested bit and preserving validity if the length
  fits, with a separate proof of panic at maximum length.
* `from_fn_general` producing the bits from sequential callback calls
  in index order, propagating a callback failure or divergence.

The [read proofs](Read.lean) separate the two obligations for `get_unchecked`.
Given a valid vector and an index below its logical length, `read_bounds`
proves the storage index is in bounds and the shift is below the block width.
Under the additional `InBoundsRead B` premise, `read_bit` proves the extracted
method returns the corresponding model bit. This premise states precisely
what Aeneas's opaque slice operation must return at valid indices. We do
not prove the premise, memory safety of the library, or any behavior for
out-of-range calls. The unconditional default contract remains open.

## Formatting boundary

The pinned Aeneas model of `Argument::new_debug` returns unit without
evaluating a formatter. The type of its unused dictionary still references
the library axiom `Formatter`. In the split-file extraction the
[external model](UsizeDebug.lean.inc) specializes just this operation
and its dictionary to the two usize arguments of the bounds panic.
[Check.lean](Check.lean) checks by definitional equality that every such
call has exactly the original Aeneas result. Only the binder of the matching
proof helper `bind_new_debug` is specialized in scratch. The generated Lean,
Rust, and contract files are unchanged. Panic text and printing are outside
the model. As in the managed profile, block laws and allocation success
are trusted.

On 2026-12-25 replay `access.ZodXmIsw` matched the pinned files and input
fingerprints. All [seven theorem roots](Audit.lean) and three generated
functions used only `propext`, `Classical.choice` and `Quot.sound`.
The five mutation and construction roots reuse prior proof scripts that
previously depended on the formatting axiom. The release read proof is
conditional as described above. The [native library tests](../predicates/README.md)
ran separately.
