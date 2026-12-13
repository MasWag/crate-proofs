# Relationship to the published code

The [release lock](../source.lock.json) fixes the crate and source hashes.
These are separate executable adaptations, with no formal equivalence theorem
between them and the release. There is no cross-verifier proof composition.

- [Collections](src/collections.rs) replaces the slice iterator and the inline
  table iterator in value.rs with a length and consecutive indices. It preserves
  the first-item case, separators and trailing space. The sink records successful
  events and may fail before appending at one absolute index. The failure trace
  excludes the failed event. This does not model a sink that mutates state on
  failure, callback payloads, concrete map iteration or a non-fused iterator.
- [Rendering](src/render.rs) replaces chunk slicing and writer calls in
  string.rs with byte emission to a vector. A double quote that needs escaping
  resets the count as the original outer loop does after a short escape.
  A control byte needing hexadecimal output is at most 127, so the two high
  digits are zero. The model takes the encoding and flags as inputs. It does
  not prove that builders calculate them or that the original slicing is safe.
  The observable here is concatenated bytes, including multiline LF insertion.
- [Numbers](src/numbers.rs) substitutes an explicit magnitude-to-digits algorithm
  for the formatting macros in integer.rs. Only i32 is covered. The float
  branch in value.rs is represented by classification inputs and a request,
  without proving the classification or Rust Display implementation.

The checked properties depend on Creusot and its standard contracts for
machine arithmetic, vectors, slices and associated logic, the Why3 translation
and the selected solvers. Allocation and resource exhaustion are outside
these claims. The [native tests](native/comparison.rs) use real release
writers and are finite evidence of correspondence only.
