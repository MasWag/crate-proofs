# Shortening a bit vector

For a valid vector over a lawful block instance, the [two proofs](Shorten.lean)
establish normal return and preservation of validity on the original Rust bodies.

* `truncate_spec` keeps the first `min(len, old_length)` bits. A larger
  request leaves the vector unchanged. Shrinking clears unused high bits.
* `pop_spec` returns the old last bit and removes it. An empty vector
  returns `None` and stays empty. The proof covers both crossing a block
  boundary and retaining the last block.

The statements reuse the list semantics from the [adapted proofs](../profiles/adapted/proofs/Proofs/Ops1.lean).
The replay extracts the release directly. It uses no adapted Rust or generated
translation of the adapted functions.

## Assumptions

The default profile supplies the representation invariant, list model and
`LawfulBlock` premise. The [external definitions](Vec.lean.inc) model
`Vec::truncate` by list prefix and `Vec::pop` by last element and remaining
prefix. These definitions assume copyable words without destructor effects.
The proof trusts this correspondence, Aeneas translation and library models.
It abstracts capacity, allocation failures and panic formatting. The
[formatting specialization](../access/README.md) used by `set` is checked
by definitional equality in [Check.lean](Check.lean).

## Replay

Prepare the [default profile](../../README.md) and run
`bash aeneas/shorten/verify.sh` from the version directory.
Replay `shorten.V6IR06st` on 2026-12-26 passed for aarch64-apple-darwin,
default features, Lean 4.35.0. The generated hashes and before and after
input snapshots matched. Both generated methods and both theorem roots
depended only on `propext`, `Classical.choice` and `Quot.sound`.

Separately, both native regression tests passed in each configuration.

```sh
cargo test --offline --locked --lib -- test_bit_vec_push_pop test_bit_vec_truncate
cargo test --offline --locked --lib --all-features -- test_bit_vec_push_pop test_bit_vec_truncate
```
