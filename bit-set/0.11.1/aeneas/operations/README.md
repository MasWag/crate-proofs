# Four in-place operations on unequal-length bit sets

The [API theorems](Operations.lean) prove [C11–C14](../profiles/default/specification.md)
for the original bit-set 0.11.1 bodies and locked bit-vec 0.10.1 dependency.
They require two valid sets and a `u32` operator instance satisfying
`LawfulU32`. In every case the resulting representation is valid. Its
logical length and block count equal the larger of the two input lengths
and block counts respectively.

| Method | Members of the updated receiver |
| --- | --- |
| `union_with` | In either input |
| `intersect_with` | In both inputs |
| `difference_with` | In the receiver only |
| `symmetric_difference_with` | In exactly one input |

For example, intersecting an eight-bit receiver with a 65-bit argument
produces a 65-bit representation even when no members remain. The second
argument is read through a shared borrow.

## Proof structure

* [Grow](Grow.lean) checks the release `BitVec::grow` case that appends
  false bits. The logical length increases by the requested amount under
  the checked-add bound. Existing membership is preserved. The call in
  `other_op` meets that bound because the target length already fits.
* [Trace](Trace.lean) and [Pad](Pad.lean) prove that the right half of
  `match_words` enumerates the right operand's blocks, then zeros, then
  stops exactly at the grown receiver's block count.
* [Loop](Loop.lean) inducts over those iterator steps. Each write changes
  the addressed block according to the closure and preserves the others.
  The proof discharges both the length assertion in the caller and the
  last-block check in the loop by using the zero tail invariant.
* [Operations](Operations.lean) instantiates the generic loop for all four
  extracted closures and converts bit-level properties to set equalities.

From the version directory, after the managed default build has supplied
the pinned tools and Lake dependencies, run `bash aeneas/operations/verify.sh`.
See [results](results.md) for assumptions and exclusions. The
[joint replay](../mutation/README.md) also checks shrinking.
