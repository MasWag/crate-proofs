# bit-vec 0.10.2 with Creusot

This workspace adds Creusot results on release bodies that the [Aeneas profiles](../README.md)
do not cover: the primitive `BitBlock` `bits`/`one`/`zero` impls and `BitVec::<u32>::new` /
`with_capacity`. It also covers the generic empty constructors and the operator-free accessors
`len`, `is_empty`, `storage`, `blocks` and `remove_all`, which the Aeneas profiles prove too. It verifies an annotation-only copy of the release `src/lib.rs`
(`scripts/annotate.py` derives it and checks the round trip back to the release bytes).
Contracts are in [specification.md](specification.md); the per-method outcome is in
[api-inventory.md](api-inventory.md); run status is in [results.md](results.md).

Creusot sees the generic operator traits on `B: BitBlock` only as uncontracted calls, and
generic `==`/`!=` on `B` requires `B: DeepModel`, which `BitBlock` does not provide.
Those bodies, and every other item not attempted here, are hidden from the Creusot build
with `#[cfg(not(creusot))]` and are not verified here; the reason is recorded per item in
[api-inventory.md](api-inventory.md). Creusot proves absence of panics and postconditions
(partial correctness); termination is not claimed. The local follow-up adds exact block iterator size hints,
front and back consumption contracts, width and storage checks, and conditional
reservation proofs. The original publication preparation predates these changes.

```sh
python3.11 scripts/verify.py
```

The runner stages a fresh workspace outside the repository's Cargo configuration, checks
the pinned Creusot/prover files and creusot-std archives, generates Coma, proves every
generated module without a cache, records which modules are closed, checks the
annotation derivation, builds the annotated crate natively, and compares input
fingerprints before and after.
