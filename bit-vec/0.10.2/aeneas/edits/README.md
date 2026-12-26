# Release proofs for byte export and concatenation

Run each command from `bit-vec/0.10.2` after building the managed default
profile on aarch64-apple-darwin. The standalone runs use that build's Lean
dependencies and the pinned Charon and Aeneas executables.

```sh
bash aeneas/edits/verify.sh
bash aeneas/edits/append/verify.sh
```

Each runner checks the locked release files, translates unchanged Rust with
the default features, verifies hashes of the generated types and functions,
and builds fresh Lean modules under `.work/runs`. Neither runner modifies
generated Rust translations. They specialize the existing Lean formatting
helper for the selected usize debug calls, check the specialization against
the library definition and audit the theorem dependencies. The expected
axioms are `propext`, `Classical.choice` and `Quot.sound`.

On 2026-12-26, `edits.hJb4w1qX` (byte export) and `append.RNNAFuig`
(concatenation) passed with Lean 4.35.0. The generated hashes matched,
the before and after input snapshots agreed, and every audited declaration
used only the three axioms above.

Both proofs assume the default profile's `LawfulBlock` laws, the validity of
the input vectors (including zero padding), faithful Rust translation,
the library models and successful allocation. They reuse mathematical
arguments from the adapted proofs. Each conclusion refers directly to the
fresh release function. The proofs do not establish allocation or capacity
behavior, machine-code equivalence or correctness of arbitrary user-defined
block implementations.

## Byte export

`bit_vec.Proofs.to_bytes_eq` proves that `BitVec::to_bytes` returns exactly
`(nbits + 7) / 8` bytes in natural-number arithmetic. Reading each byte from
its most significant bit to its least yields the logical vector followed
by exactly `(8 - nbits % 8) % 8` zero bits. The proof covers empty and
partially filled vectors and needs no extra bound on the length. The
rounding expression is mathematical, so the proof separately checks the
machine indices used in both Rust loops.

`Reverse.lean.inc` models the primitive `u8::reverse_bits` by Lean bit-vector
reversal. `Table.lean` proves the release initializer fills all 256 entries
of `REVERSE_TABLE` and that the lookup reverses the bit positions.
`Bytes.lean` then proves the nested loops in `src/lib.rs:1545–1563`.

## Concatenation

`bit_vec.Proofs.append_eq` proves that `BitVec::append` returns two valid
vectors when the sum of the input bit lengths fits in usize. The destination
contains the original bits followed by the source bits, and the source
is empty. The proof checks the source padding assertion. It handles both
the aligned storage append and the unaligned loop in `src/lib.rs:1389–1418`,
including the decision to keep or discard the final block.

The standalone extraction omits the consuming iterator's `next` and
`next_back` roots so its only `Option::unwrap` call operates on a mutable
reference. The runner omits the corresponding unrelated contracts and
drain helper from its staged default specifications. The `append` models
interpret `reserve` as preserving contents, full-range `drain` as an empty
source and a cursor over its old words, and `last_mut().unwrap()` as
returning a word and a write-back operation. The loop exhausts the drain.
The models also cover vector append and pop. They do not describe dropping
an iterator early, allocator failure or destructor effects.

## Why release remove remains open

A probe replacing `crate::BitVec::to_bytes` in the byte export extraction
selection with `crate::BitVec::remove` generated Lean files. In the reversed
mutable slice loop at `src/lib.rs:1968–1972`, Rust stores a shifted word
through `*block_ref`. In the generated `BitVec.remove_loop.body`, the
bitwise OR result is discarded as `let _ ← ...bitor t1 t2`. The continuation
calls `next_back r` without the new word. The generated call also expects
four components from the reverse iterator's pair-valued `next` interface.
Explicitly including
`{impl core::iter::traits::iterator::Iterator for core::iter::adapters::rev::Rev}::next`
in Charon triggered a translation error. Including the iterator's `rev`
method as well did not restore the missing update. A faithful proof needs
a translation preserving that write-back. This is a translation blocker,
not evidence of a Rust defect. The adapted result remains separate.

## Native checks

On 2026-12-26, `cargo test --locked --offline --lib to_bytes` passed one
test and `cargo test --locked --offline --lib append` passed four. These
filtered tests provide examples independently of the Lean checks.
