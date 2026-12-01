# Registered Aeneas results

The accepted managed run `default-lxzm7bqw` passed on `aarch64-apple-darwin`.
It used unmodified Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`,
unmodified Charon `08d7c9d50144bd84848212c24701253585e90d1f`,
Rust `nightly-2026-09-17` for extraction and Lean 4.35.0 for checking.

The runner restored the pinned release, applied and checked the Hamming
patch, regenerated all three translations and compared each with its maintained
model, cleaned the local Lake package, and rebuilt and audited the named
theorems. All three are theorem declarations and each depends only on
`propext`, `Classical.choice`, and `Quot.sound`. Before-and-after input
fingerprints match.

| Theorem | Checked subject |
| --- | --- |
| `StrsimProofs.generic_hamming_spec` | Adapted generic Hamming with preserved public signature |
| `StrsimProof.levenshtein_scalars_correct` | Adapted indexed Levenshtein kernel |
| `StrsimOsaProof.osa_distance_scalars_correct` | Adapted indexed OSA kernel |

The [contracts](specification.md) state the inputs, arithmetic and iterator
premises, and the source correspondence. The release-equivalence arguments
are source reviews supported by finite tests. The three theorems cover their
own adapted executable bodies. The mathematical specification and theorem
statements retain the earlier profile's scope and premises.

Native Rust 1.94.1 passed 88 release unit tests, 8 integration tests, 11
doctests, and 4 adaptation comparison tests. The adaptation checks exercise
cross-type non-fused Hamming iterators, indexed distance comparisons
with the release, and a case distinguishing OSA from unrestricted
Damerau–Levenshtein. These observations are separate from the theorem results.

The [evidence summary](evidence/summary.json) records the original receipt
and fingerprints. The [archive descriptor](evidence/archive.json) identifies
the retained local evidence archive with SHA-256 `cd071a67501b85e9cf827871e825d020ba905a868dac553ac66512e4655c40ec`.
