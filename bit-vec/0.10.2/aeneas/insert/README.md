# Insert on the release implementation

From the bit-vec 0.10.2 directory prepare the managed default profile and
run `bash aeneas/insert/verify.sh` on `aarch64-apple-darwin`. The replay
checks restored release files against the source lock, extends the default
selection with `BitVec::insert`, and checks the [generated hashes](generated.sha256).
It uses the unchanged release and its default features.

For a [valid vector over a lawful block type](../profiles/default/proofs/Specs.lean),
[insert_spec](Insert.lean) covers three outcomes in the Aeneas model.

* An index up to and including the old length succeeds when the new length
  fits in `usize`. Validity is preserved and the logical sequence is exactly
  Lean's `List.insertIdx` applied to the old bits, index and new bit.
* An index past the old length returns a panic.
* An in-range insertion at maximum length returns integer overflow.

The [proof](Insert.lean) reuses the first-word arithmetic and bit relations
from the adapted profile. It proves the release iterator loop separately.
A logical vector tracks words processed so far, the next carry is the high
bit of the previous word, and applying the accumulated mutable writeback
reconstructs the processed prefix followed by the remaining suffix.
No adapted Rust or adapted extraction enters this replay.

The [external model](FunsExternal.lean) represents mutable slice iteration
by Aeneas's `Slice.iter_mut`, matching the call in the [pinned Rust library](library.sha256).
It specializes the panic path's display operations to the unit model.
[Check.lean](Check.lean) checks equality with Aeneas's display-argument
model for `usize`. Panic text, allocation failure, compiled code and Rust
library internals are outside the claim. The block laws and correspondence
of the extractor and library models to Rust remain assumptions.
[Audit.lean](Audit.lean) checks dependencies for the generated method, loop
proof and public contract against Lean's three standard axioms.
