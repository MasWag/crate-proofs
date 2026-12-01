# Registered Aeneas profile for strsim 0.11.1

This workspace uses upstream Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`
and Lean 4.35.0, the combination registered on proofs.rs. The earlier workspace
in the parent directory retains its Aeneas `b434e6e8` profile.

Run from this directory on `aarch64-apple-darwin`.

```bash
bash scripts/setup.sh
bash scripts/verify.sh
```

The runner restores the pinned release, derives the Hamming subject from the
patch, compares all three fresh translations with the maintained Lean files,
cleans the local Lake package and checks theorem declarations and their
transitive axioms. It logs native release and correspondence tests separately
and checks input fingerprints before and after verification. Cache reuse is
supported through the [managed runner](../../../verification/aeneas-management.md).

The three contracts and release correspondence arguments are in the
[specification](specification.md). The Hamming theorem covers the generic
adaptation with an unchanged public signature. The indexed Levenshtein and OSA
kernels have local checked theorems. The only public API recorder mapping in
this workspace is `generic_hamming`.
